import OMAReductions.R_oeis_a250201_R1
import Mathlib

/-!
# Proof of `oeis-a250201.R1.H1`

For every `2 ≤ n ≤ 100`, we exhibit an explicit integer `b ≥ 2` such that
`homCyclotomic n b (b - 1)` is a prime integer.

The proof consists of three kernel-verified components:
1. **Homogeneous cyclotomic evaluation via divisor products**: using
   `∏ d ∈ n.divisors, cyclotomic d ℤ = X ^ n - 1`, we prove that
   `∏ d ∈ n.divisors, homCyclotomic d b (b - 1) = b ^ n - (b - 1) ^ n` for all
   `n ≥ 1` and `b ≥ 2`. This allows verifying `homCyclotomic n b (b - 1) = P`
   directly from a short verified divisor-value table by exact integer multiplication.
2. **Kernel-checked primality certificates**: we formalize small trial division
   (`N < 10000`), Pocklington `N - 1` (both quadratic `F ^ 2 > N` and cubic
   Brillhart–Lehmer–Selfridge `F ^ 3 > N`), generalized Morrison `N + 1` in the
   quadratic ring `(ZMod p)[√d]` (both quadratic and cubic), and combined
   `N - 1` / `N + 1` CRT certificates (`lcm(F₁, F₂) ^ 2 > N`). Modular
   exponentiations are verified by base-256 pure `Nat` arithmetic (`powMod256`)
   and 16-bit checkpointed quadratic arithmetic (`checkQPow`), with explicit
   modular inverses avoiding `Nat.gcd` inside the kernel.
3. **Finite case split over `2 ≤ n ≤ 100`**: a topologically ordered DAG of
   verified prime certificates and 99 witness theorems closes `OMA.solution`.
-/

namespace A250201H1Proof

open Polynomial

private lemma nbeq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  rw [Nat.beq_eq]
private lemma nbeq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nbeq_true]
private lemma nblt_true {a b : ℕ} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]
private lemma nblt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← Bool.not_eq_true, nblt_true]

-- ### 1. Homogeneous cyclotomic product identity and divisor-table verifier

private def evalHom (P : ℤ[X]) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i * y ^ (P.natDegree - i)

private lemma evalHom_cast_rat (P : ℤ[X]) (x y : ℤ) (hy : (y : ℚ) ≠ 0) :
    (evalHom P x y : ℚ) = (y : ℚ) ^ P.natDegree * Polynomial.aeval ((x : ℚ) / (y : ℚ)) P := by
  unfold evalHom
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (y : ℚ) ^ P.natDegree = (y : ℚ) ^ i * (y : ℚ) ^ (P.natDegree - i) := by
    rw [← pow_add, add_tsub_cancel_of_le hle]
  rw [div_pow, hsplit]
  have hyi : (y : ℚ) ^ i ≠ 0 := pow_ne_zero i hy
  simp only [eq_intCast]
  field_simp [hyi]

private lemma evalHom_mul {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (P * Q) x y = evalHom P x y * evalHom Q x y := by
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, evalHom_cast_rat _ _ _ hyq, evalHom_cast_rat _ _ _ hyq,
    evalHom_cast_rat _ _ _ hyq, map_mul, hP.natDegree_mul hQ, pow_add]
  ring

private lemma evalHom_prod {s : Finset ℕ} {f : ℕ → ℤ[X]}
    (hf : ∀ d ∈ s, (f d).Monic) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (∏ d ∈ s, f d) x y = ∏ d ∈ s, evalHom (f d) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evalHom]
  | insert a s ha ih =>
    have hfa : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ d ∈ s, (f d).Monic := fun d hd => hf d (Finset.mem_insert_of_mem hd)
    have hprod : (∏ d ∈ s, f d).Monic := Polynomial.monic_prod_of_monic s f hfs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, evalHom_mul hfa hprod hy, ih hfs]

private lemma evalHom_X_pow_sub_one {n : ℕ} (hn : 1 ≤ n) {x y : ℤ} (hy : y ≠ 0) :
    evalHom (X ^ n - 1 : ℤ[X]) x y = x ^ n - y ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  apply Int.cast_injective (α := ℚ)
  rw [evalHom_cast_rat _ _ _ hyq]
  have hdeg : (X ^ n - 1 : ℤ[X]).natDegree = n := by
    have := Polynomial.natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
    simpa [hn0] using this
  rw [hdeg, map_sub, map_pow, aeval_X, map_one, div_pow]
  have hyn : (y : ℚ) ^ n ≠ 0 := pow_ne_zero n hyq
  push_cast
  field_simp [hyn]

private lemma prod_homCyclotomic_eq {n : ℕ} (hn : 1 ≤ n) {b : ℕ} (hb : 2 ≤ b) :
    ∏ d ∈ n.divisors, OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) =
      (b : ℤ) ^ n - ((b - 1 : ℕ) : ℤ) ^ n := by
  have hy : ((b - 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hmon : ∀ d ∈ n.divisors, (Polynomial.cyclotomic d ℤ).Monic :=
    fun d _ => Polynomial.cyclotomic.monic d ℤ
  have hprod : ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = X ^ n - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
  have hev : ∀ d, OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) =
      evalHom (Polynomial.cyclotomic d ℤ) (b : ℤ) ((b - 1 : ℕ) : ℤ) := fun _ => rfl
  simp_rw [hev]
  rw [← evalHom_prod hmon hy, hprod, evalHom_X_pow_sub_one hn hy]

private def lookupVal : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, d => if Nat.beq k d then v else lookupVal rest d

private def prodDivList (tbl : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (k, v) :: rest =>
    if Nat.beq (Nat.mod d k) 0 then Nat.mul v (prodDivList tbl d rest)
    else prodDivList tbl d rest

private def checkDivTbl (n b : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  let rec hasAll : ℕ → Bool
    | 0 => true
    | k + 1 =>
      let ok := if Nat.beq (Nat.mod n (k + 1)) 0 then Nat.blt 0 (lookupVal tbl (k + 1)) else true
      ok && hasAll k
  let rec checkEq : List (ℕ × ℕ) → Bool
    | [] => true
    | (d, v) :: rest =>
      Nat.blt 0 d && Nat.blt 0 v &&
      Nat.beq (prodDivList tbl d tbl) (Nat.sub (Nat.pow b d) (Nat.pow (Nat.sub b 1) d)) &&
      checkEq rest
  let rec noDup : List (ℕ × ℕ) → ℕ → Bool
    | [], _ => true
    | (d, _) :: rest, prev => Nat.blt prev d && noDup rest d
  noDup tbl 0 && hasAll n && checkEq tbl

private lemma lookupVal_mem {tbl : List (ℕ × ℕ)} {d : ℕ} (h : 0 < lookupVal tbl d) :
    (d, lookupVal tbl d) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupVal] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold lookupVal at h ⊢
    by_cases hkd : k = d
    · subst hkd; simp
    · have hbeq : Nat.beq k d = false := nbeq_false.mpr hkd
      rw [hbeq] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

private lemma checkDivTbl_noDup_strict : ∀ (tbl : List (ℕ × ℕ)) (prev : ℕ),
    checkDivTbl.noDup tbl prev = true →
    (∀ p ∈ tbl, prev < p.1) ∧ (tbl.map Prod.fst).Nodup := by
  intro tbl
  induction tbl with
  | nil => intro prev _; exact ⟨by simp, List.nodup_nil⟩
  | cons hd tl ih =>
    intro prev h
    rcases hd with ⟨d, v⟩
    unfold checkDivTbl.noDup at h
    simp only [Bool.and_eq_true, nblt_true] at h
    obtain ⟨hgt, htl⟩ := h
    obtain ⟨hall, hnd⟩ := ih d htl
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hgt
      · exact lt_trans hgt (hall p hmem)
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨p, hp, rfl⟩
      exact lt_irrefl _ (hall p hp)

private lemma lookupVal_of_mem_nodup {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    {d v : ℕ} (hmem : (d, v) ∈ tbl) : lookupVal tbl d = v := by
  induction tbl with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, w⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold lookupVal
    rcases List.mem_cons.mp hmem with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp
    · have hne : k ≠ d := by
        intro heq; subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(k, v), htl, rfl⟩)
      rw [nbeq_false.mpr hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 htl

private lemma checkDivTbl_hasAll {n : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ m, checkDivTbl.hasAll n tbl m = true →
      ∀ k, 1 ≤ k → k ≤ m → k ∣ n → 0 < lookupVal tbl k := by
  intro m
  induction m with
  | zero => intro _ k hk1 hk0; omega
  | succ m ih =>
    intro h k hk1 hkm hdiv
    unfold checkDivTbl.hasAll at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · have hmod : Nat.beq (Nat.mod n (m + 1)) 0 = true :=
        nbeq_true.mpr (Nat.mod_eq_zero_of_dvd hdiv)
      have h1 := h.1
      rw [hmod] at h1
      simpa [nblt_true] using h1
    · exact ih h.2 k hk1 (Nat.lt_succ_iff.mp hlt) hdiv

private lemma checkDivTbl_checkEq {b : ℕ} {tbl : List (ℕ × ℕ)} :
    ∀ L, checkDivTbl.checkEq b tbl L = true →
      ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2 ∧
        prodDivList tbl p.1 tbl = b ^ p.1 - (b - 1) ^ p.1 := by
  intro L
  induction L with
  | nil => intro _ p hp; cases hp
  | cons hd tl ih =>
    intro h p hp
    rcases hd with ⟨d, v⟩
    unfold checkDivTbl.checkEq at h
    simp only [Bool.and_eq_true, nblt_true, nbeq_true] at h
    rcases List.mem_cons.mp hp with rfl | htl
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 p htl

private lemma prodDivList_eq_finset_prod {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    (hpos : ∀ p ∈ tbl, 0 < p.1) (d : ℕ) (hd_pos : 0 < d)
    (hcov : ∀ k, k ∣ d → 0 < lookupVal tbl k) :
    prodDivList tbl d tbl = ∏ k ∈ d.divisors, lookupVal tbl k := by
  have hgen : ∀ L : List (ℕ × ℕ), (L.map Prod.fst).Nodup →
      (∀ p ∈ L, 0 < p.1) → (∀ p ∈ L, lookupVal tbl p.1 = p.2) →
      prodDivList tbl d L = ∏ k ∈ (L.map Prod.fst).toFinset.filter (· ∣ d), lookupVal tbl k := by
    intro L
    induction L with
    | nil => intro _ _ _; simp [prodDivList]
    | cons hd tl ih =>
      intro hndL hposL hluL
      rcases hd with ⟨k, v⟩
      rw [List.map_cons, List.nodup_cons] at hndL
      have hpos_tl : ∀ p ∈ tl, 0 < p.1 := fun p hp => hposL p (List.mem_cons_of_mem _ hp)
      have hlu_tl : ∀ p ∈ tl, lookupVal tbl p.1 = p.2 := fun p hp => hluL p (List.mem_cons_of_mem _ hp)
      have hih := ih hndL.2 hpos_tl hlu_tl
      have hk_notmem : k ∉ (tl.map Prod.fst).toFinset := by
        simpa [List.mem_toFinset] using hndL.1
      unfold prodDivList
      by_cases hkd : k ∣ d
      · have hmod : Nat.beq (Nat.mod d k) 0 = true :=
          nbeq_true.mpr (Nat.mod_eq_zero_of_dvd hkd)
        rw [hmod]
        simp only [↓reduceIte, List.map_cons, List.toFinset_cons, Finset.filter_insert, hkd]
        rw [Finset.prod_insert (by simp [hk_notmem]), hluL (k, v) (List.mem_cons_self ..), ← hih]
        rfl
      · have hmod : Nat.beq (Nat.mod d k) 0 = false :=
          nbeq_false.mpr fun hz => hkd (Nat.dvd_of_mod_eq_zero hz)
        rw [hmod]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.toFinset_cons,
          Finset.filter_insert, hkd]
        exact hih
  rw [hgen tbl hnd hpos (fun p hp => lookupVal_of_mem_nodup hnd hp)]
  congr 1
  ext k
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hkd⟩
    exact ⟨hkd, hd_pos.ne'⟩
  · rintro ⟨hkd, _⟩
    have hmem := lookupVal_mem (hcov k hkd)
    exact ⟨⟨(k, lookupVal tbl k), hmem, rfl⟩, hkd⟩

private lemma homCyclotomic_eq_of_checkDivTbl {n b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b)
    {tbl : List (ℕ × ℕ)} (hchk : checkDivTbl n b tbl = true) :
    OMA.S_oeis_a250201.homCyclotomic n (b : ℤ) ((b - 1 : ℕ) : ℤ) = (lookupVal tbl n : ℤ) := by
  unfold checkDivTbl at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hnd0, hall⟩, heq⟩ := hchk
  obtain ⟨hpos_tbl, hnd⟩ := checkDivTbl_noDup_strict tbl 0 hnd0
  have hcov_n : ∀ k, k ∣ n → 0 < lookupVal tbl k := by
    intro k hkn
    have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn (by omega)
    have hkn_le : k ≤ n := Nat.le_of_dvd (by omega) hkn
    exact checkDivTbl_hasAll n hall k hk1 hkn_le hkn
  have hmain : ∀ d, d ∣ n →
      OMA.S_oeis_a250201.homCyclotomic d (b : ℤ) ((b - 1 : ℕ) : ℤ) = (lookupVal tbl d : ℤ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdn
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hcov_d : ∀ k, k ∣ d → 0 < lookupVal tbl k := fun k hkd => hcov_n k (dvd_trans hkd hdn)
      have hd_mem : (d, lookupVal tbl d) ∈ tbl := lookupVal_mem (hcov_n d hdn)
      have hprod_nat : ∏ k ∈ d.divisors, lookupVal tbl k = b ^ d - (b - 1) ^ d := by
        rw [← prodDivList_eq_finset_prod hnd hpos_tbl d hd_pos hcov_d]
        exact (checkDivTbl_checkEq tbl heq (d, lookupVal tbl d) hd_mem).2.2
      have hle_pow : (b - 1) ^ d ≤ b ^ d := Nat.pow_le_pow_left (Nat.sub_le b 1) d
      have hprod_int : (∏ k ∈ d.divisors, (lookupVal tbl k : ℤ)) =
          (b : ℤ) ^ d - ((b - 1 : ℕ) : ℤ) ^ d := by
        rw [← Nat.cast_prod, hprod_nat, Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
      have hcyc_prod := prod_homCyclotomic_eq hd_pos hb
      have hsplit : d.divisors = insert d d.properDivisors := by
        ext k
        simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
        constructor
        · rintro ⟨hkd, _⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hd_pos hkd) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hkd, hlt⟩
        · rintro (rfl | ⟨hkd, _⟩)
          · exact ⟨dvd_rfl, hd_pos.ne'⟩
          · exact ⟨hkd, hd_pos.ne'⟩
      have hd_not_prop : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
      rw [hsplit, Finset.prod_insert hd_not_prop] at hcyc_prod hprod_int
      have hprop_eq : ∏ k ∈ d.properDivisors,
            OMA.S_oeis_a250201.homCyclotomic k (b : ℤ) ((b - 1 : ℕ) : ℤ) =
          ∏ k ∈ d.properDivisors, (lookupVal tbl k : ℤ) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [Nat.mem_properDivisors] at hk
        exact ih k hk.2 (dvd_trans hk.1 hdn)
      rw [hprop_eq] at hcyc_prod
      have hprop_ne : (∏ k ∈ d.properDivisors, (lookupVal tbl k : ℤ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        rw [Nat.mem_properDivisors] at hk
        exact Int.ofNat_ne_zero.mpr (hcov_d k hk.1).ne'
      exact mul_right_cancel₀ hprop_ne (hcyc_prod.trans hprod_int.symm)
  exact hmain n dvd_rfl

-- ### 2. Small trial-division primality (`N < 10000`)

private def trialOdd (N : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt N (Nat.mul d d) then true
    else if Nat.beq (Nat.mod N d) 0 then false
    else trialOdd N fuel (Nat.add d 2)

private def isSmallPrime (N : ℕ) : Bool :=
  if Nat.beq N 2 then true
  else if Nat.blt N 2 then false
  else if Nat.beq (Nat.mod N 2) 0 then false
  else trialOdd N 60 3

private lemma trialOdd_spec (N : ℕ) : ∀ fuel d,
    Odd d → 3 ≤ d → trialOdd N fuel d = true →
    ∀ k, d ≤ k → k * k ≤ N → Odd k → ¬ k ∣ N := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; simp [trialOdd] at h
  | succ fuel ih =>
    intro d hodd hd3 h k hdk hkN hkodd hkdvd
    unfold trialOdd at h
    by_cases hstop : N < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hb1 : Nat.blt N (Nat.mul d d) = false := nblt_false.mpr hstop
      rw [hb1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd0 : Nat.mod N d = 0
      · have hb2 : Nat.beq (Nat.mod N d) 0 = true := nbeq_true.mpr hd0
        rw [hb2] at h; simp at h
      · have hb2 : Nat.beq (Nat.mod N d) 0 = false := nbeq_false.mpr hd0
        rw [hb2] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
        · exact hd0 (Nat.mod_eq_zero_of_dvd hkdvd)
        · have hstep : d + 2 ≤ k := by
            rcases hodd with ⟨a, rfl⟩
            rcases hkodd with ⟨b, rfl⟩
            omega
          exact ih (d + 2) (by rcases hodd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩)
            (by omega) h k hstep hkN hkodd hkdvd

private lemma prime_of_isSmallPrime {N : ℕ} (h : isSmallPrime N = true) : Nat.Prime N := by
  unfold isSmallPrime at h
  by_cases h2 : N = 2
  · subst h2; exact Nat.prime_two
  · rw [nbeq_false.mpr h2] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlt2 : N < 2
    · have : Nat.blt N 2 = true := nblt_true.mpr hlt2
      rw [this] at h; simp at h
    · have hb1 : Nat.blt N 2 = false := nblt_false.mpr hlt2
      rw [hb1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : N % 2 = 0
      · have : Nat.beq (Nat.mod N 2) 0 = true := nbeq_true.mpr heven
        rw [this] at h; simp at h
      · have hb2 : Nat.beq (Nat.mod N 2) 0 = false := nbeq_false.mpr heven
        rw [hb2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, fun k hk2 hklt hkdiv => ?_⟩
        -- Use minFac of N, which is ≤ √N!
        have hmin_prime : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
        have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
        have hmin_sq : N.minFac * N.minFac ≤ N := by
          have hcomp : ¬ Nat.Prime N := fun hp => by
            rcases hp.eq_one_or_self_of_dvd k hkdiv with rfl | rfl <;> omega
          have := Nat.minFac_sq_le_self (by omega) hcomp
          simpa [sq] using this
        have hmin_ne2 : N.minFac ≠ 2 := by
          intro hm2; rw [hm2] at hmin_dvd; exact heven (Nat.mod_eq_zero_of_dvd hmin_dvd)
        have hmin_odd : Odd N.minFac := hmin_prime.odd_of_ne_two hmin_ne2
        have hmin_ge3 : 3 ≤ N.minFac := by have := hmin_prime.two_le; omega
        exact trialOdd_spec N 60 3 ⟨1, rfl⟩ le_rfl h N.minFac hmin_ge3 hmin_sq hmin_odd hmin_dvd

-- ### 3. Base-256 pure `Nat` modular exponentiation and Pocklington `N - 1`

private def powMod256 (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => Nat.mod 1 m
  | fuel + 1, e =>
    Nat.mod (Nat.mul (Nat.pow (powMod256 m a fuel (Nat.div e 256)) 256) (Nat.pow a (Nat.mod e 256))) m

private def div256Zero : ℕ → ℕ → Bool
  | 0, e => Nat.beq e 0
  | fuel + 1, e => div256Zero fuel (Nat.div e 256)

private lemma powMod256_zmod {m p a : ℕ} (hp : p ∣ m) (hm : 1 < m) :
    ∀ fuel e, div256Zero fuel e = true →
      ((powMod256 m a fuel e : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    unfold div256Zero at he
    have he0 : e = 0 := nbeq_true.mp he
    subst he0
    unfold powMod256
    change ((1 % m : ℕ) : ZMod p) = (a : ZMod p) ^ 0
    rw [Nat.mod_eq_of_lt hm]
    simp
  | succ fuel ih =>
    intro e he
    unfold div256Zero at he
    have hih := ih (e / 256) he
    unfold powMod256
    have hmod_cast : ∀ x : ℕ, ((Nat.mod x m : ℕ) : ZMod p) = (x : ZMod p) := fun x => by
      have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
      have h2 : ((x % m + m * (x / m) : ℕ) : ZMod p) = (x : ZMod p) := by rw [h1]
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m p).mpr hp, zero_mul, add_zero] at h2
      exact h2
    rw [hmod_cast]
    change (((powMod256 m a fuel (e / 256)) ^ 256 * a ^ (e % 256) : ℕ) : ZMod p) = (a : ZMod p) ^ e
    push_cast
    rw [hih, ← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod e 256]

private lemma coprime_of_mul_mod_one {x inv m p : ℕ} (hp_prime : Nat.Prime p) (hpm : p ∣ m)
    (hmul : (x * inv) % m = 1) : ¬ p ∣ x := by
  intro hpx
  have h1 : p ∣ (x * inv) % m := by
    have hdiv : p ∣ x * inv := dvd_mul_of_dvd_left hpx inv
    have hmod := Nat.dvd_sub (hdiv) (dvd_mul_of_dvd_left hpm (x * inv / m))
    rwa [← Nat.mod_eq_sub_mul_div] at hmod
  rw [hmul] at h1
  exact hp_prime.not_dvd_one h1

-- Pocklington factor witness: `(q, e, a, inv)` where `inv` is inverse of `a^((N-1)/q) + N - 1 mod N`
private def checkPockList (N fuel : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, accF => Nat.beq (Nat.mod (Nat.sub N 1) accF) 0
  | (q, e, a, inv) :: rest, prevQ, accF =>
    Nat.blt prevQ q && Nat.blt 0 e &&
    Nat.beq (powMod256 N a fuel (Nat.sub N 1)) 1 &&
    let x := powMod256 N a fuel (Nat.div (Nat.sub N 1) q)
    Nat.beq (Nat.mod (Nat.mul (Nat.sub (Nat.add x N) 1) inv) N) 1 &&
    checkPockList N fuel rest q (Nat.mul accF (Nat.pow q e))

private def prodFList : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (q, e, _, _) :: rest, acc => prodFList rest (Nat.mul acc (Nat.pow q e))

private lemma pock_prime_power_dvd {N p q e a inv fuel : ℕ}
    (hN1 : 1 < N) (hp_prime : Nat.Prime p) (hpN : p ∣ N)
    (hq_prime : Nat.Prime q) (_he_pos : 0 < e) (hqe_dvd : q ^ e ∣ N - 1)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hf1 : powMod256 N a fuel (N - 1) = 1)
    (hinv : ((powMod256 N a fuel ((N - 1) / q) + N - 1) * inv) % N = 1) :
    q ^ e ∣ p - 1 := by
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hfuel_q : div256Zero fuel ((N - 1) / q) = true := by
    have hmono : ∀ f x y, x ≤ y → div256Zero f y = true → div256Zero f x = true := by
      intro f
      induction f with
      | zero =>
        intro x y hxy hy
        unfold div256Zero at hy ⊢
        have hy0 : y = 0 := nbeq_true.mp hy
        exact nbeq_true.mpr (by omega)
      | succ f ih =>
        intro x y hxy hy
        exact ih (x / 256) (y / 256) (Nat.div_le_div_right hxy) hy
    exact hmono fuel _ _ (Nat.div_le_self _ _) hfuel
  have ha_pow : (a : ZMod p) ^ (N - 1) = 1 := by
    rw [← powMod256_zmod hpN hN1 fuel (N - 1) hfuel, hf1]; simp
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at ha_pow
    exact zero_ne_one ha_pow
  have ha_q_ne1 : (a : ZMod p) ^ ((N - 1) / q) ≠ 1 := by
    intro h1
    rw [← powMod256_zmod hpN hN1 fuel ((N - 1) / q) hfuel_q] at h1
    set x := powMod256 N a fuel ((N - 1) / q)
    have hdiv_x : p ∣ x + N - 1 := by
      have hcast : ((x + N - 1 : ℕ) : ZMod p) = 0 := by
        have hle : 1 ≤ x + N := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, h1, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
        ring
      exact (ZMod.natCast_eq_zero_iff (x + N - 1) p).mp hcast
    exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv_x
  have hord_dvd_N1 : orderOf (a : ZMod p) ∣ N - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hord_ndvd : ¬ orderOf (a : ZMod p) ∣ (N - 1) / q := fun h =>
    ha_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord_dvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hqe_dvd_ord : q ^ e ∣ orderOf (a : ZMod p) := by
    rcases hord_dvd_N1 with ⟨k, hk⟩
    have hq_ndvd_k : ¬ q ∣ k := by
      intro hqk
      rcases hqk with ⟨m, rfl⟩
      apply hord_ndvd
      refine ⟨m, ?_⟩
      have hq_pos : 0 < q := hq_prime.pos
      have : (orderOf (a : ZMod p) * (q * m)) / q = orderOf (a : ZMod p) * m := by
        rw [show orderOf (a : ZMod p) * (q * m) = (orderOf (a : ZMod p) * m) * q by ring,
          Nat.mul_div_cancel _ hq_pos]
      rw [hk, this]
    have hcop : Nat.Coprime (q ^ e) k := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_left e
    rw [hk] at hqe_dvd
    exact hcop.dvd_of_dvd_mul_right hqe_dvd
  exact dvd_trans hqe_dvd_ord hord_dvd_p1

private lemma checkPockList_dvd_pred {N fuel : ℕ} (hN1 : 1 < N)
    (hfuel : div256Zero fuel (N - 1) = true) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (prevQ accF : ℕ),
      (∀ t ∈ L, Nat.Prime t.1) →
      (∀ p, Nat.Prime p → p ∣ N → accF ∣ p - 1) →
      (∀ q, q ∈ L.map Prod.fst → Nat.Coprime accF q) →
      checkPockList N fuel L prevQ accF = true →
      ∀ p, Nat.Prime p → p ∣ N → prodFList L accF ∣ p - 1 := by
  intro L
  induction L with
  | nil =>
    intro prevQ accF _ hacc _ _ p hp hpN
    exact hacc p hp hpN
  | cons hd tl ih =>
    intro prevQ accF hprimes hacc hcop hchk p hp hpN
    rcases hd with ⟨q, e, a, inv⟩
    unfold checkPockList at hchk
    simp only [Bool.and_eq_true, nblt_true, nbeq_true] at hchk
    obtain ⟨⟨⟨hprevq, hepos⟩, hf1⟩, hinv, hrest⟩ := hchk
    have hq_prime : Nat.Prime q := hprimes (q, e, a, inv) (List.mem_cons_self ..)
    have hF_dvd : prodFList tl (accF * q ^ e) ∣ N - 1 := by
      have hfin : ∀ L' pq af, checkPockList N fuel L' pq af = true → prodFList L' af ∣ N - 1 := by
        intro L'
        induction L' with
        | nil =>
          intro pq af hc
          unfold checkPockList at hc
          exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
        | cons x xs ih' =>
          intro pq af hc
          rcases x with ⟨q', e', a', inv'⟩
          unfold checkPockList at hc
          simp only [Bool.and_eq_true] at hc
          exact ih' q' (af * q' ^ e') hc.2.2
      exact hfin tl q (accF * q ^ e) hrest
    have hmul_dvd : accF * q ^ e ∣ prodFList tl (accF * q ^ e) := by
      have hbase : ∀ L' af, af ∣ prodFList L' af := by
        intro L'
        induction L' with
        | nil => intro af; exact dvd_rfl
        | cons x xs ih' =>
          intro af
          rcases x with ⟨q', e', a', inv'⟩
          exact dvd_trans (dvd_mul_right af (q' ^ e')) (ih' _)
      exact hbase tl (accF * q ^ e)
    have hqe_dvd_N1 : q ^ e ∣ N - 1 := dvd_trans (dvd_trans (dvd_mul_left _ _) hmul_dvd) hF_dvd
    have hqe_dvd_p1 : ∀ r, Nat.Prime r → r ∣ N → q ^ e ∣ r - 1 := fun r hr hrN =>
      pock_prime_power_dvd hN1 hr hrN hq_prime hepos hqe_dvd_N1 hfuel hf1 hinv
    have hacc_qe : ∀ r, Nat.Prime r → r ∣ N → accF * q ^ e ∣ r - 1 := by
      intro r hr hrN
      have hcop_q : Nat.Coprime accF q := hcop q (by simp)
      exact (hcop_q.pow_right e).mul_dvd_of_dvd_of_dvd (hacc r hr hrN) (hqe_dvd_p1 r hr hrN)
    have hlt_tl : ∀ t ∈ tl, q < t.1 := by
      have hinc : ∀ L' pq af, checkPockList N fuel L' pq af = true → ∀ t ∈ L', pq < t.1 := by
        intro L'
        induction L' with
        | nil => intro _ _ _ t ht; cases ht
        | cons x xs ih' =>
          intro pq af hc t ht
          rcases x with ⟨q', e', a', inv'⟩
          unfold checkPockList at hc
          simp only [Bool.and_eq_true, nblt_true] at hc
          rcases List.mem_cons.mp ht with rfl | hxs
          · exact hc.1.1.1
          · exact lt_trans hc.1.1.1 (ih' q' _ hc.2.2 t hxs)
      exact hinc tl q (accF * q ^ e) hrest
    have hcop_tl : ∀ q', q' ∈ tl.map Prod.fst → Nat.Coprime (accF * q ^ e) q' := by
      intro q' hq'
      rw [List.mem_map] at hq'
      rcases hq' with ⟨t, ht, rfl⟩
      have h1 : Nat.Coprime accF t.1 := hcop t.1 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
      have ht_prime : Nat.Prime t.1 := hprimes t (List.mem_cons_of_mem _ ht)
      have hne : q ≠ t.1 := (hlt_tl t ht).ne
      have h2 : Nat.Coprime (q ^ e) t.1 :=
        ((Nat.coprime_primes hq_prime ht_prime).mpr hne).pow_left e
      exact h1.mul_left h2
    exact ih q (accF * q ^ e) (fun t ht => hprimes t (List.mem_cons_of_mem _ ht))
      hacc_qe hcop_tl hrest p hp hpN

-- ### 4. Quadratic ring `(ZMod p)[√d]` and generalized Morrison `N + 1`

private structure Quad (p d : ℕ) where
  re : ZMod p
  im : ZMod p

private lemma Quad.ext {p d : ℕ} {x y : Quad p d} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only [Quad.mk.injEq]; exact ⟨h1, h2⟩

private instance instCommRingQuad (p d : ℕ) : CommRing (Quad p d) where
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.re, -a.im⟩
  mul a b := ⟨a.re * b.re + (d : ZMod p) * a.im * b.im, a.re * b.im + a.im * b.re⟩
  one := ⟨1, 0⟩
  nsmul n a := ⟨n • a.re, n • a.im⟩
  zsmul n a := ⟨n • a.re, n • a.im⟩
  add_assoc a b c := Quad.ext (add_assoc ..) (add_assoc ..)
  zero_add a := Quad.ext (zero_add _) (zero_add _)
  add_zero a := Quad.ext (add_zero _) (add_zero _)
  add_comm a b := Quad.ext (add_comm ..) (add_comm ..)
  neg_add_cancel a := Quad.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero a := Quad.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := Quad.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := Quad.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := Quad.ext
    (by change ((n : ℤ) + 1) • a.re = (n : ℤ) • a.re + a.re; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • a.im = (n : ℤ) • a.im + a.im; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := Quad.ext
    (by change Int.negSucc n • a.re = -((n.succ : ℤ) • a.re); rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • a.im = -((n.succ : ℤ) • a.im); rw [negSucc_zsmul, natCast_zsmul])
  mul_assoc a b c := Quad.ext
    (by change (a.re * b.re + ↑d * a.im * b.im) * c.re + ↑d * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + ↑d * b.im * c.im) + ↑d * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re + ↑d * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + ↑d * b.im * c.im); ring)
  one_mul a := Quad.ext
    (by change 1 * a.re + ↑d * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := Quad.ext
    (by change a.re * 1 + ↑d * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := Quad.ext
    (by change a.re * b.re + ↑d * a.im * b.im = b.re * a.re + ↑d * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  left_distrib a b c := Quad.ext
    (by change a.re * (b.re + c.re) + ↑d * a.im * (b.im + c.im) =
          (a.re * b.re + ↑d * a.im * b.im) + (a.re * c.re + ↑d * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := Quad.ext
    (by change (a.re + b.re) * c.re + ↑d * (a.im + b.im) * c.im =
          (a.re * c.re + ↑d * a.im * c.im) + (b.re * c.re + ↑d * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := Quad.ext
    (by change 0 * a.re + ↑d * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := Quad.ext
    (by change a.re * 0 + ↑d * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)

private lemma quad_add_re {p d : ℕ} (a b : Quad p d) : (a + b).re = a.re + b.re := rfl
private lemma quad_add_im {p d : ℕ} (a b : Quad p d) : (a + b).im = a.im + b.im := rfl
private lemma quad_mul_re {p d : ℕ} (a b : Quad p d) :
    (a * b).re = a.re * b.re + (d : ZMod p) * a.im * b.im := rfl
private lemma quad_mul_im {p d : ℕ} (a b : Quad p d) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl
private lemma quad_zero_re {p d : ℕ} : (0 : Quad p d).re = 0 := rfl
private lemma quad_zero_im {p d : ℕ} : (0 : Quad p d).im = 0 := rfl
private lemma quad_one_re {p d : ℕ} : (1 : Quad p d).re = 1 := rfl
private lemma quad_one_im {p d : ℕ} : (1 : Quad p d).im = 0 := rfl

private lemma quad_natCast (p d n : ℕ) : ((n : Quad p d)) = ⟨(n : ZMod p), 0⟩ := by
  induction n with
  | zero => exact Quad.ext (by simp [quad_zero_re]) (by simp [quad_zero_im])
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    exact Quad.ext (by simp only [quad_add_re, quad_one_re, Nat.cast_add, Nat.cast_one])
      (by simp only [quad_add_im, quad_one_im, add_zero])

private instance instCharPQuad (p d : ℕ) : CharP (Quad p d) p where
  cast_eq_zero_iff n := by
    rw [quad_natCast]
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := congrArg Quad.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro h
      exact Quad.ext ((ZMod.natCast_eq_zero_iff n p).mpr h) rfl

private lemma quad_pow_odd_im {p d : ℕ} (v : ZMod p) :
    ∀ k : ℕ, (⟨0, v⟩ : Quad p d) ^ (2 * k + 1) = ⟨0, v ^ (2 * k + 1) * (d : ZMod p) ^ k⟩ := by
  intro k
  induction k with
  | zero =>
    apply Quad.ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, sq]
    apply Quad.ext <;> simp only [quad_mul_re, quad_mul_im] <;> ring

private lemma quad_pow_pred_or_succ_eq_one {p d : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (hd0 : (d : ZMod p) ≠ 0) (u v : ZMod p) (hnorm : u ^ 2 - (d : ZMod p) * v ^ 2 = 1) :
    (IsSquare (d : ZMod p) → (⟨u, v⟩ : Quad p d) ^ (p - 1) = 1) ∧
    (¬ IsSquare (d : ZMod p) → (⟨u, v⟩ : Quad p d) ^ (p + 1) = 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by norm_num) hdiv
    have := hp_prime.two_le
    omega
  constructor
  · rintro ⟨s, hs⟩
    have hs2 : s ^ 2 = (d : ZMod p) := by simpa [sq] using hs.symm
    have hs0 : s ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hs2; exact hd0 hs2.symm
    let φ : Quad p d →+* ZMod p × ZMod p :=
      { toFun := fun x => (x.re + x.im * s, x.re - x.im * s)
        map_one' := by simp [quad_one_re, quad_one_im]
        map_mul' := fun a b => by
          ext <;> simp only [quad_mul_re, quad_mul_im, Prod.fst_mul, Prod.snd_mul]
          · calc (a.re * b.re + ↑d * a.im * b.im) + (a.re * b.im + a.im * b.re) * s
                = (a.re * b.re + s ^ 2 * a.im * b.im) + (a.re * b.im + a.im * b.re) * s := by rw [hs2]
              _ = (a.re + a.im * s) * (b.re + b.im * s) := by ring
          · calc (a.re * b.re + ↑d * a.im * b.im) - (a.re * b.im + a.im * b.re) * s
                = (a.re * b.re + s ^ 2 * a.im * b.im) - (a.re * b.im + a.im * b.re) * s := by rw [hs2]
              _ = (a.re - a.im * s) * (b.re - b.im * s) := by ring
        map_zero' := by simp [quad_zero_re, quad_zero_im]
        map_add' := fun a b => by
          ext <;> simp only [quad_add_re, quad_add_im, Prod.fst_add, Prod.snd_add] <;> ring }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : a.re + a.im * s = b.re + b.im * s := congrArg Prod.fst hab
      have h2 : a.re - a.im * s = b.re - b.im * s := congrArg Prod.snd hab
      have hre2 : (2 : ZMod p) * a.re = 2 * b.re := by linear_combination h1 + h2
      have him2 : (2 : ZMod p) * s * a.im = 2 * s * b.im := by linear_combination h1 - h2
      exact Quad.ext (mul_left_cancel₀ h2_ne0 hre2) (mul_left_cancel₀ (mul_ne_zero h2_ne0 hs0) him2)
    have hprod1 : (u + v * s) * (u - v * s) = 1 := by
      calc (u + v * s) * (u - v * s) = u ^ 2 - s ^ 2 * v ^ 2 := by ring
        _ = u ^ 2 - (d : ZMod p) * v ^ 2 := by rw [hs2]
        _ = 1 := hnorm
    have hu1 : u + v * s ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
    have hu2 : u - v * s ≠ 0 := right_ne_zero_of_mul_eq_one hprod1
    apply hφ_inj
    rw [map_pow, map_one]
    ext
    · exact ZMod.pow_card_sub_one_eq_one hu1
    · exact ZMod.pow_card_sub_one_eq_one hu2
  · intro hnsq
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have hdiv2 : 2 * (p / 2) + 1 = p := by rcases hp_odd with ⟨k, rfl⟩; omega
    have hleg : (d : ZMod p) ^ (p / 2) = -1 := by
      have h1 : (legendreSym p (d : ℤ) : ZMod p) = ((d : ℤ) : ZMod p) ^ (p / 2) :=
        legendreSym.eq_pow p (d : ℤ)
      have h2 : legendreSym p (d : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa using hnsq
      rw [h2] at h1
      simpa using h1.symm
    have hsplit : (⟨u, v⟩ : Quad p d) = ⟨u, 0⟩ + ⟨0, v⟩ :=
      Quad.ext (by simp only [quad_add_re, add_zero]) (by simp only [quad_add_im, zero_add])
    have hfrob : (⟨u, v⟩ : Quad p d) ^ p = ⟨u, -v⟩ := by
      rw [hsplit, add_pow_char]
      have hu_p : (⟨u, 0⟩ : Quad p d) ^ p = ⟨u, 0⟩ := by
        have hpow : ∀ n : ℕ, (⟨u, 0⟩ : Quad p d) ^ n = ⟨u ^ n, 0⟩ := fun n => by
          induction n with
          | zero => exact Quad.ext (by simp [quad_one_re]) (by simp [quad_one_im])
          | succ n ih => rw [pow_succ, ih]; apply Quad.ext <;> simp only [quad_mul_re, quad_mul_im] <;> ring
        rw [hpow p, ZMod.pow_card]
      have hv_p : (⟨0, v⟩ : Quad p d) ^ p = ⟨0, -v⟩ := by
        have hv_p' := quad_pow_odd_im (p := p) (d := d) v (p / 2)
        rw [hdiv2, ZMod.pow_card, hleg] at hv_p'
        simpa using hv_p'
      rw [hu_p, hv_p]
      exact Quad.ext (by simp only [quad_add_re, add_zero]) (by simp only [quad_add_im, zero_add])
    rw [pow_succ, hfrob]
    apply Quad.ext
    · simp only [quad_mul_re, quad_one_re]
      linear_combination hnorm
    · simp only [quad_mul_im, quad_one_im]
      ring

-- Checkpointed 16-bit quadratic-ring exponentiation
private def qMul (d m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.add (Nat.mul a.1 b.1) (Nat.mul d (Nat.mul a.2 b.2))) m,
   Nat.mod (Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1)) m)

private def qPowBits (d m : ℕ) (base : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, cur => cur
  | fuel + 1, e, cur =>
    let r := qPowBits d m base fuel (Nat.div e 2) cur
    let sq := qMul d m r r
    match Nat.mod e 2 with
    | 0 => sq
    | _ => qMul d m sq base

private def checkQPow (d m : ℕ) (base : ℕ × ℕ) (E : ℕ) (target : ℕ × ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ × ℕ → ℕ → Bool
  | [], cur, accE => Nat.beq accE E && Nat.beq cur.1 target.1 && Nat.beq cur.2 target.2
  | (chunk, nx, ny) :: rest, cur, accE =>
    if Nat.blt chunk 65536 then
      let r := qPowBits d m base 16 chunk cur
      if Nat.beq r.1 nx && Nat.beq r.2 ny then
        checkQPow d m base E target rest (nx, ny) (Nat.add (Nat.mul accE 65536) chunk)
      else false
    else false

private def toQuad (p d : ℕ) (x : ℕ × ℕ) : Quad p d := ⟨(x.1 : ZMod p), (x.2 : ZMod p)⟩

private lemma toQuad_qMul {m p d : ℕ} (hpm : p ∣ m) (a b : ℕ × ℕ) :
    toQuad p d (qMul d m a b) = toQuad p d a * toQuad p d b := by
  have hmod : ∀ x : ℕ, ((Nat.mod x m : ℕ) : ZMod p) = (x : ZMod p) := fun x => by
    have h1 : x % m + m * (x / m) = x := Nat.mod_add_div x m
    have h2 : ((x % m + m * (x / m) : ℕ) : ZMod p) = (x : ZMod p) := by rw [h1]
    rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_mul, add_zero] at h2
    exact h2
  apply Quad.ext
  · simp only [toQuad, qMul, quad_mul_re]
    rw [hmod]
    change ((a.1 * b.1 + d * (a.2 * b.2) : ℕ) : ZMod p) = _
    push_cast; ring
  · simp only [toQuad, qMul, quad_mul_im]
    rw [hmod]
    change ((a.1 * b.2 + a.2 * b.1 : ℕ) : ZMod p) = _
    push_cast; ring

private lemma toQuad_qPowBits {m p d : ℕ} (hpm : p ∣ m) (base cur : ℕ × ℕ) :
    ∀ fuel e, e < 2 ^ fuel →
      toQuad p d (qPowBits d m base fuel e cur) =
        (toQuad p d cur) ^ (2 ^ fuel) * (toQuad p d base) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [qPowBits]
  | succ fuel ih =>
    intro e he
    have hdiv : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
      omega
    unfold qPowBits
    have hih := ih (e / 2) hdiv
    change toQuad p d (match e % 2 with
      | 0 => qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)
      | _ => qMul d m (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) base) = _
    rcases Nat.mod_two_eq_zero_or_one e with hm0 | hm1
    · rw [hm0]
      change toQuad p d (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) = _
      rw [toQuad_qMul hpm, hih]
      calc (toQuad p d cur ^ 2 ^ fuel * toQuad p d base ^ (e / 2)) *
            (toQuad p d cur ^ 2 ^ fuel * toQuad p d base ^ (e / 2))
          = (toQuad p d cur ^ 2 ^ fuel * toQuad p d cur ^ 2 ^ fuel) *
            (toQuad p d base ^ (e / 2) * toQuad p d base ^ (e / 2)) := by ring
        _ = toQuad p d cur ^ (2 ^ (fuel + 1)) * toQuad p d base ^ e := by
            rw [← pow_add, ← pow_add, show 2 ^ fuel + 2 ^ fuel = 2 ^ (fuel + 1) by ring,
              show e / 2 + e / 2 = e by omega]
    · rw [hm1]
      change toQuad p d (qMul d m (qMul d m (qPowBits d m base fuel (e / 2) cur) (qPowBits d m base fuel (e / 2) cur)) base) = _
      rw [toQuad_qMul hpm, toQuad_qMul hpm, hih]
      calc (toQuad p d cur ^ 2 ^ fuel * toQuad p d base ^ (e / 2)) *
            (toQuad p d cur ^ 2 ^ fuel * toQuad p d base ^ (e / 2)) * toQuad p d base
          = (toQuad p d cur ^ 2 ^ fuel * toQuad p d cur ^ 2 ^ fuel) *
            (toQuad p d base ^ (e / 2) * toQuad p d base ^ (e / 2) * toQuad p d base) := by ring
        _ = toQuad p d cur ^ (2 ^ (fuel + 1)) * toQuad p d base ^ e := by
            rw [← pow_add, ← pow_add, ← pow_succ, show 2 ^ fuel + 2 ^ fuel = 2 ^ (fuel + 1) by ring,
              show e / 2 + e / 2 + 1 = e by omega]

private lemma checkQPow_spec {m p d : ℕ} (hpm : p ∣ m) (base target : ℕ × ℕ) (E : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (cur : ℕ × ℕ) (accE : ℕ),
      toQuad p d cur = (toQuad p d base) ^ accE →
      checkQPow d m base E target steps cur accE = true →
      (toQuad p d base) ^ E = toQuad p d target := by
  intro steps
  induction steps with
  | nil =>
    intro cur accE hcur hchk
    unfold checkQPow at hchk
    simp only [Bool.and_eq_true, nbeq_true] at hchk
    obtain ⟨⟨rfl, h1⟩, h2⟩ := hchk
    rw [← hcur]
    exact Quad.ext (by simp [toQuad, h1]) (by simp [toQuad, h2])
  | cons hd tl ih =>
    intro cur accE hcur hchk
    rcases hd with ⟨chunk, nx, ny⟩
    unfold checkQPow at hchk
    by_cases hlt : chunk < 65536
    · have hb1 : Nat.blt chunk 65536 = true := nblt_true.mpr hlt
      rw [hb1] at hchk; simp only [↓reduceIte] at hchk
      set r := qPowBits d m base 16 chunk cur
      by_cases hr : r.1 = nx ∧ r.2 = ny
      · have hb2 : (Nat.beq r.1 nx && Nat.beq r.2 ny) = true := by
          simp [hr.1, hr.2]
        rw [hb2] at hchk; simp only [↓reduceIte] at hchk
        have hnext : toQuad p d (nx, ny) = (toQuad p d base) ^ (accE * 65536 + chunk) := by
          have hr_eq : toQuad p d (nx, ny) = toQuad p d r := Quad.ext (by simp [toQuad, hr.1]) (by simp [toQuad, hr.2])
          rw [hr_eq, toQuad_qPowBits hpm base cur 16 chunk (by norm_num; exact hlt), hcur,
            ← pow_mul, ← pow_add]
          rfl
        exact ih (nx, ny) (accE * 65536 + chunk) hnext hchk
      · have hb2 : (Nat.beq r.1 nx && Nat.beq r.2 ny) = false := by
          cases h1 : Nat.beq r.1 nx <;> cases h2 : Nat.beq r.2 ny <;> simp_all
        rw [hb2] at hchk; simp at hchk
    · have hb1 : Nat.blt chunk 65536 = false := nblt_false.mpr hlt
      rw [hb1] at hchk; simp at hchk

-- Morrison witness for a single `(q, e)` with fixed `d` and `(u, v)`
-- Format: `(q, e, u, v, steps_full, rx, ry, steps_q, isY, inv)`
private structure MorrItem where
  q : ℕ
  e : ℕ
  u : ℕ
  v : ℕ
  stepsFull : List (ℕ × ℕ × ℕ)
  rx : ℕ
  ry : ℕ
  stepsQ : List (ℕ × ℕ × ℕ)
  isY : Bool
  inv : ℕ

private def checkMorrItem (N d : ℕ) (it : MorrItem) : Bool :=
  Nat.blt 0 it.e &&
  Nat.beq (Nat.mod (Nat.mul it.u it.u) N) (Nat.mod (Nat.add 1 (Nat.mul d (Nat.mul it.v it.v))) N) &&
  checkQPow d N (it.u, it.v) (Nat.add N 1) (1, 0) it.stepsFull (1, 0) 0 &&
  checkQPow d N (it.u, it.v) (Nat.div (Nat.add N 1) it.q) (it.rx, it.ry) it.stepsQ (1, 0) 0 &&
  (if it.isY then Nat.beq (Nat.mod (Nat.mul it.ry it.inv) N) 1
   else Nat.beq (Nat.mod (Nat.mul (Nat.sub (Nat.add it.rx N) 1) it.inv) N) 1)

private def checkMorrList (N d : ℕ) : List MorrItem → ℕ → ℕ → Bool
  | [], _, accF => Nat.beq (Nat.mod (Nat.add N 1) accF) 0
  | it :: rest, prevQ, accF =>
    Nat.blt prevQ it.q && checkMorrItem N d it &&
    checkMorrList N d rest it.q (Nat.mul accF (Nat.pow it.q it.e))

private def prodMorrList : List MorrItem → ℕ → ℕ
  | [], acc => acc
  | it :: rest, acc => prodMorrList rest (Nat.mul acc (Nat.pow it.q it.e))

private lemma morr_prime_power_dvd {N d invD p : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hp_prime : Nat.Prime p) (hpN : p ∣ N)
    (hinvD : (d * invD) % N = 1)
    {it : MorrItem} (hq_prime : Nat.Prime it.q) (hqe_dvd : it.q ^ it.e ∣ N + 1)
    (hchk : checkMorrItem N d it = true) :
    (IsSquare (d : ZMod p) → it.q ^ it.e ∣ p - 1) ∧
    (¬ IsSquare (d : ZMod p) → it.q ^ it.e ∣ p + 1) := by
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpN; have := Nat.mod_eq_zero_of_dvd hpN; omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h0
    exact coprime_of_mul_mod_one hp_prime hpN hinvD ((ZMod.natCast_eq_zero_iff d p).mp h0)
  unfold checkMorrItem at hchk
  simp only [Bool.and_eq_true, nblt_true, nbeq_true] at hchk
  obtain ⟨⟨⟨⟨he_pos, hnorm_nat⟩, hfull⟩, hqpow⟩, hinv⟩ := hchk
  have hnorm : ((it.u : ZMod p)) ^ 2 - (d : ZMod p) * ((it.v : ZMod p)) ^ 2 = 1 := by
    have hmod_eq : ∀ x y : ℕ, x % N = y % N → (x : ZMod p) = (y : ZMod p) := fun x y h => by
      have hsub : ∀ z : ℕ, ((z % N : ℕ) : ZMod p) = (z : ZMod p) := fun z => by
        have h1 := Nat.mod_add_div z N
        have h2 : ((z % N + N * (z / N) : ℕ) : ZMod p) = (z : ZMod p) := by rw [h1]
        rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff N p).mpr hpN, zero_mul, add_zero] at h2
        exact h2
      rw [← hsub x, h, hsub y]
    have hcast := hmod_eq (it.u * it.u) (1 + d * (it.v * it.v)) hnorm_nat
    push_cast at hcast
    linear_combination hcast
  set α : Quad p d := toQuad p d (it.u, it.v)
  have h1_init : toQuad p d (1, 0) = α ^ 0 := Quad.ext (by simp [toQuad, quad_one_re]) (by simp [toQuad, quad_one_im])
  have hα_full : α ^ (N + 1) = 1 := by
    have h := checkQPow_spec hpN (it.u, it.v) (1, 0) (N + 1) it.stepsFull (1, 0) 0 h1_init hfull
    exact h.trans (Quad.ext (by simp [toQuad, quad_one_re]) (by simp [toQuad, quad_one_im]))
  have hα_q : α ^ ((N + 1) / it.q) = toQuad p d (it.rx, it.ry) :=
    checkQPow_spec hpN (it.u, it.v) (it.rx, it.ry) ((N + 1) / it.q) it.stepsQ (1, 0) 0 h1_init hqpow
  have hα_q_ne1 : α ^ ((N + 1) / it.q) ≠ 1 := by
    intro h1
    rw [hα_q] at h1
    cases hy_flag : it.isY
    · rw [hy_flag] at hinv
      simp only [Bool.false_eq_true, ↓reduceIte, nbeq_true] at hinv
      have hre : (it.rx : ZMod p) = 1 := congrArg Quad.re h1
      have hdiv : p ∣ it.rx + N - 1 := by
        have hcast : ((it.rx + N - 1 : ℕ) : ZMod p) = 0 := by
          have hle : 1 ≤ it.rx + N := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, hre, (ZMod.natCast_eq_zero_iff N p).mpr hpN]
          ring
        exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv
    · rw [hy_flag] at hinv
      simp only [↓reduceIte, nbeq_true] at hinv
      have him : (it.ry : ZMod p) = 0 := congrArg Quad.im h1
      have hdiv : p ∣ it.ry := (ZMod.natCast_eq_zero_iff _ p).mp him
      exact coprime_of_mul_mod_one hp_prime hpN hinv hdiv
  have hord_dvd : orderOf α ∣ N + 1 := orderOf_dvd_of_pow_eq_one hα_full
  have hord_ndvd : ¬ orderOf α ∣ (N + 1) / it.q := fun h =>
    hα_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hqe_dvd_ord : it.q ^ it.e ∣ orderOf α := by
    rcases hord_dvd with ⟨k, hk⟩
    have hq_ndvd_k : ¬ it.q ∣ k := by
      intro hqk
      rcases hqk with ⟨m, rfl⟩
      apply hord_ndvd
      refine ⟨m, ?_⟩
      have : (orderOf α * (it.q * m)) / it.q = orderOf α * m := by
        rw [show orderOf α * (it.q * m) = (orderOf α * m) * it.q by ring,
          Nat.mul_div_cancel _ hq_prime.pos]
      rw [hk, this]
    have hcop : Nat.Coprime (it.q ^ it.e) k := (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_k).pow_left it.e
    rw [hk] at hqe_dvd
    exact hcop.dvd_of_dvd_mul_right hqe_dvd
  obtain ⟨hsq, hnsq⟩ := quad_pow_pred_or_succ_eq_one hp2 hd0 (it.u : ZMod p) (it.v : ZMod p) hnorm
  exact ⟨fun hs => dvd_trans hqe_dvd_ord (orderOf_dvd_of_pow_eq_one (hsq hs)),
    fun hns => dvd_trans hqe_dvd_ord (orderOf_dvd_of_pow_eq_one (hnsq hns))⟩

private lemma checkMorrList_dvd_pm {N d invD : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hinvD : (d * invD) % N = 1) :
    ∀ (L : List MorrItem) (prevQ accF : ℕ),
      (∀ it ∈ L, Nat.Prime it.q) →
      (∀ p, Nat.Prime p → p ∣ N →
        (IsSquare (d : ZMod p) → accF ∣ p - 1) ∧ (¬ IsSquare (d : ZMod p) → accF ∣ p + 1)) →
      (∀ q, q ∈ L.map MorrItem.q → Nat.Coprime accF q) →
      checkMorrList N d L prevQ accF = true →
      ∀ p, Nat.Prime p → p ∣ N →
        (IsSquare (d : ZMod p) → prodMorrList L accF ∣ p - 1) ∧
        (¬ IsSquare (d : ZMod p) → prodMorrList L accF ∣ p + 1) := by
  intro L
  induction L with
  | nil =>
    intro prevQ accF _ hacc _ _ p hp hpN
    exact hacc p hp hpN
  | cons it tl ih =>
    intro prevQ accF hprimes hacc hcop hchk p hp hpN
    unfold checkMorrList at hchk
    simp only [Bool.and_eq_true, nblt_true] at hchk
    obtain ⟨⟨hprevq, hit⟩, hrest⟩ := hchk
    have hq_prime : Nat.Prime it.q := hprimes it (List.mem_cons_self ..)
    have hF_dvd : prodMorrList tl (accF * it.q ^ it.e) ∣ N + 1 := by
      have hfin : ∀ L' pq af, checkMorrList N d L' pq af = true → prodMorrList L' af ∣ N + 1 := by
        intro L'
        induction L' with
        | nil =>
          intro pq af hc; unfold checkMorrList at hc
          exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
        | cons x xs ih' =>
          intro pq af hc; unfold checkMorrList at hc; simp only [Bool.and_eq_true] at hc
          exact ih' x.q (af * x.q ^ x.e) hc.2
      exact hfin tl it.q (accF * it.q ^ it.e) hrest
    have hmul_dvd : accF * it.q ^ it.e ∣ prodMorrList tl (accF * it.q ^ it.e) := by
      have hbase : ∀ L' af, af ∣ prodMorrList L' af := by
        intro L'
        induction L' with
        | nil => intro af; exact dvd_rfl
        | cons x xs ih' => intro af; exact dvd_trans (dvd_mul_right af (x.q ^ x.e)) (ih' _)
      exact hbase tl (accF * it.q ^ it.e)
    have hqe_dvd_N1 : it.q ^ it.e ∣ N + 1 := dvd_trans (dvd_trans (dvd_mul_left _ _) hmul_dvd) hF_dvd
    have hacc_qe : ∀ r, Nat.Prime r → r ∣ N →
        (IsSquare (d : ZMod r) → accF * it.q ^ it.e ∣ r - 1) ∧
        (¬ IsSquare (d : ZMod r) → accF * it.q ^ it.e ∣ r + 1) := by
      intro r hr hrN
      have hcop_q : Nat.Coprime accF it.q := hcop it.q (by simp)
      obtain ⟨h1, h2⟩ := hacc r hr hrN
      obtain ⟨h3, h4⟩ := morr_prime_power_dvd hN_odd hN1 hr hrN hinvD hq_prime hqe_dvd_N1 hit
      exact ⟨fun hs => (hcop_q.pow_right it.e).mul_dvd_of_dvd_of_dvd (h1 hs) (h3 hs),
        fun hns => (hcop_q.pow_right it.e).mul_dvd_of_dvd_of_dvd (h2 hns) (h4 hns)⟩
    have hlt_tl : ∀ t ∈ tl, it.q < t.q := by
      have hinc : ∀ L' pq af, checkMorrList N d L' pq af = true → ∀ t ∈ L', pq < t.q := by
        intro L'
        induction L' with
        | nil => intro _ _ _ t ht; cases ht
        | cons x xs ih' =>
          intro pq af hc t ht; unfold checkMorrList at hc
          simp only [Bool.and_eq_true, nblt_true] at hc
          rcases List.mem_cons.mp ht with rfl | hxs
          · exact hc.1.1
          · exact lt_trans hc.1.1 (ih' x.q _ hc.2 t hxs)
      exact hinc tl it.q (accF * it.q ^ it.e) hrest
    have hcop_tl : ∀ q', q' ∈ tl.map MorrItem.q → Nat.Coprime (accF * it.q ^ it.e) q' := by
      intro q' hq'
      rw [List.mem_map] at hq'
      rcases hq' with ⟨t, ht, rfl⟩
      have h1 : Nat.Coprime accF t.q := hcop t.q (by simp; right; exact ⟨t, ht, rfl⟩)
      have ht_prime : Nat.Prime t.q := hprimes t (List.mem_cons_of_mem _ ht)
      have h2 : Nat.Coprime (it.q ^ it.e) t.q :=
        ((Nat.coprime_primes hq_prime ht_prime).mpr (hlt_tl t ht).ne).pow_left it.e
      exact h1.mul_left h2
    exact ih it.q (accF * it.q ^ it.e) (fun t ht => hprimes t (List.mem_cons_of_mem _ ht))
      hacc_qe hcop_tl hrest p hp hpN

-- ### 5. Four final primality deduction rules: Pocklington (sq/cube), Morrison (sq/cube), Combined

private lemma not_sq_of_between {d t : ℕ} (h1 : t * t < d) (h2 : d < (t + 1) * (t + 1)) :
    ∀ k : ℕ, k * k ≠ d := by
  intro k hk
  by_cases hkt : k ≤ t
  · have : k * k ≤ t * t := Nat.mul_le_mul hkt hkt
    omega
  · have hge : t + 1 ≤ k := by omega
    have : (t + 1) * (t + 1) ≤ k * k := Nat.mul_le_mul hge hge
    omega

private lemma dvd_pred_of_all_prime_dvd_pred {F : ℕ} :
    ∀ m : ℕ, 1 ≤ m → (∀ p, Nat.Prime p → p ∣ m → F ∣ p - 1) → m % F = 1 % F := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hall
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
    · rfl
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      rcases hpm with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      have hkm : k < m := by
        have hp2 := hp.two_le
        nlinarith
      have hk_mod : k % F = 1 % F :=
        ih k hkm hk1 fun q hq hqk => hall q hq (by rw [hk]; exact dvd_mul_of_dvd_right hqk p)
      have hp_mod : p % F = 1 % F := by
        have h1 : F ∣ p - 1 := hall p hp ⟨k, hk⟩
        rcases h1 with ⟨c, hc⟩
        have hp1 : 1 ≤ p := hp.one_le
        have hpeq : p = 1 + F * c := by omega
        rw [hpeq, Nat.add_mul_mod_self_left]
      rw [hk, Nat.mul_mod, hp_mod, hk_mod, ← Nat.mul_mod, one_mul]

private lemma prime_of_pock_sq {N F fuel : ℕ} (hN1 : 1 < N) (hF2 : N < F * F)
    (L : List (ℕ × ℕ × ℕ × ℕ)) (hF_eq : prodFList L 1 = F)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes : ∀ t ∈ L, Nat.Prime t.1)
    (hchk : checkPockList N fuel L 0 1 = true) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 := by
    intro p hp hpN
    rw [← hF_eq]
    exact checkPockList_dvd_pred hN1 hfuel L 0 1 hprimes (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
  by_contra hcomp
  have hp : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
  have hsq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hFp : F ∣ N.minFac - 1 := hdvd N.minFac hp (Nat.minFac_dvd N)
  have hle : F ≤ N.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have : F * F ≤ N.minFac * N.minFac := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma prime_of_pock_cube {N F fuel t : ℕ} (hN1 : 1 < N) (hF1 : 1 < F) (hF3 : N < F * F * F)
    (L : List (ℕ × ℕ × ℕ × ℕ)) (hF_eq : prodFList L 1 = F)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes : ∀ x ∈ L, Nat.Prime x.1)
    (hchk : checkPockList N fuel L 0 1 = true)
    (hnsq : let R := (N - 1) / F; let s := R / F; let r := R % F;
      r * r < 4 * s ∨ (t * t < r * r - 4 * s ∧ r * r - 4 * s < (t + 1) * (t + 1))) :
    Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 := by
    intro p hp hpN
    rw [← hF_eq]
    exact checkPockList_dvd_pred hN1 hfuel L 0 1 hprimes (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
  have hFN1 : F ∣ N - 1 := by
    have hfin : ∀ L' pq af, checkPockList N fuel L' pq af = true → prodFList L' af ∣ N - 1 := by
      intro L'; induction L' with
      | nil => intro pq af hc; exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
      | cons x xs ih' =>
        intro pq af hc; rcases x with ⟨q', e', a', inv'⟩
        unfold checkPockList at hc; simp only [Bool.and_eq_true] at hc
        exact ih' q' (af * q' ^ e') hc.2.2
    rw [← hF_eq]; exact hfin L 0 1 hchk
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpm : p ∣ N := Nat.minFac_dvd N
  rcases hpm with ⟨q, hNq⟩
  have hq_gt1 : 1 < q := by
    have hne : p ≠ N := fun h => hcomp (h ▸ hp)
    have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hNq; omega
    have : q ≠ 1 := by intro h1; rw [h1, mul_one] at hNq; exact hne hNq.symm
    omega
  have hp_mod : F ∣ p - 1 := hdvd p hp ⟨q, hNq⟩
  have hq_mod : q % F = 1 % F :=
    dvd_pred_of_all_prime_dvd_pred q (by omega) fun r hr hrq =>
      hdvd r hr (by rw [hNq]; exact dvd_mul_of_dvd_right hrq p)
  rcases hp_mod with ⟨a, ha⟩
  have hp_eq : p = a * F + 1 := by
    have hp1 := hp.one_le
    rw [mul_comm] at ha; omega
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0; have : a = 0 := by omega
    rw [this, zero_mul, zero_add] at hp_eq; have := hp.two_le; omega
  set b := q / F
  have hq_eq : q = b * F + 1 := by
    have h1 := Nat.div_add_mod q F
    rw [hq_mod, Nat.mod_eq_of_lt hF1, mul_comm] at h1
    exact h1.symm
  have hb_pos : 1 ≤ b := by
    by_contra hb0; push Not at hb0
    have hb_eq0 : b = 0 := Nat.lt_one_iff.mp hb0
    rw [hb_eq0, zero_mul, zero_add] at hq_eq; omega
  have hN_exp : N = a * b * F * F + (a + b) * F + 1 := by
    calc N = p * q := hNq
      _ = (a * F + 1) * (b * F + 1) := by rw [hp_eq, hq_eq]
      _ = a * b * F * F + (a + b) * F + 1 := by ring
  have hab_lt : a + b < F := by
    by_contra hge; push Not at hge
    have hab_mul : F - 1 ≤ a * b := by
      have h1 : a + b - 1 ≤ a * b := by
        zify [ha_pos, hb_pos, show 1 ≤ a + b by omega]
        nlinarith [show (0 : ℤ) ≤ (a - 1) * (b - 1) by nlinarith]
      omega
    have h1 : (F - 1) * F * F ≤ a * b * F * F :=
      Nat.mul_le_mul_right F (Nat.mul_le_mul_right F hab_mul)
    have h2 : F * F ≤ (a + b) * F := Nat.mul_le_mul_right F hge
    have hFsub : (F - 1) * F * F + F * F = F * F * F := by
      have hF1' : 1 ≤ F := by omega
      calc (F - 1) * F * F + F * F = ((F - 1) + 1) * F * F := by ring
        _ = F * F * F := by rw [Nat.sub_add_cancel hF1']
    omega
  have hR_eq : (N - 1) / F = a * b * F + (a + b) := by
    have hNsub : N - 1 = (a * b * F + (a + b)) * F := by
      rw [hN_exp]; simp only [Nat.add_sub_cancel]; ring
    rw [hNsub, Nat.mul_div_cancel _ (by omega)]
  have hs_eq : ((N - 1) / F) / F = a * b := by
    rw [hR_eq, show a * b * F + (a + b) = (a + b) + F * (a * b) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hab_lt, zero_add]
  have hr_eq : ((N - 1) / F) % F = a + b := by
    rw [hR_eq, show a * b * F + (a + b) = (a + b) + F * (a * b) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab_lt]
  dsimp only at hnsq
  rw [hs_eq, hr_eq] at hnsq
  have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
    have hz : (4 * (a * b) : ℤ) ≤ ((a + b) * (a + b) : ℤ) := by nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast hz
  rcases hnsq with hlt | ⟨h1, h2⟩
  · omega
  · have hdiff : ∀ x y : ℕ, (x + y) * (x + y) - 4 * (x * y) =
        (if y ≤ x then x - y else y - x) * (if y ≤ x then x - y else y - x) := fun x y => by
      have h4xy : 4 * (x * y) ≤ (x + y) * (x + y) := by
        have hz : (4 * (x * y) : ℤ) ≤ ((x + y) * (x + y) : ℤ) := by nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
        exact_mod_cast hz
      by_cases hyx : y ≤ x
      · rw [if_pos hyx]; zify [hyx, h4xy]; ring
      · rw [if_neg hyx]
        have hxy : x ≤ y := by omega
        zify [hxy, h4xy]; ring
    exact not_sq_of_between h1 h2 (if b ≤ a then a - b else b - a) (hdiff a b).symm

private lemma prime_of_morr_sq {N F d invD : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hF1 : 1 < F) (hF2 : N < (F - 1) * (F - 1))
    (hinvD : (d * invD) % N = 1)
    (L : List MorrItem) (hF_eq : prodMorrList L 1 = F)
    (hprimes : ∀ it ∈ L, Nat.Prime it.q)
    (hchk : checkMorrList N d L 0 1 = true) : Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 ∨ F ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L 0 1 hprimes
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
    rw [hF_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  by_contra hcomp
  have hp : Nat.Prime N.minFac := Nat.minFac_prime (by omega)
  have hsq : N.minFac * N.minFac ≤ N := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hle : F - 1 ≤ N.minFac := by
    rcases hdvd N.minFac hp (Nat.minFac_dvd N) with h1 | h2
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  have : (F - 1) * (F - 1) ≤ N.minFac * N.minFac := Nat.mul_le_mul hle hle
  omega

private lemma mod_pm_one_of_all_prime {F : ℕ} (hF : 2 < F) :
    ∀ m : ℕ, 1 ≤ m → (∀ p, Nat.Prime p → p ∣ m → F ∣ p - 1 ∨ F ∣ p + 1) →
      m % F = 1 ∨ (m + 1) % F = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hall
    rcases Nat.eq_or_lt_of_le hm1 with rfl | hgt1
    · left; exact Nat.mod_eq_of_lt (by omega)
    · set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      rcases Nat.minFac_dvd m with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      have hkm : k < m := by have := hp.two_le; nlinarith
      have hkm_mod := ih k hkm hk1 fun q hq hqk => hall q hq (by rw [hk]; exact dvd_mul_of_dvd_right hqk p)
      have hpm_mod : p % F = 1 ∨ (p + 1) % F = 0 := by
        rcases hall p hp ⟨k, hk⟩ with h1 | h2
        · left
          rcases h1 with ⟨c, hc⟩
          have hp1 := hp.one_le
          have : p = 1 + F * c := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · right; exact Nat.mod_eq_zero_of_dvd h2
      rcases hpm_mod with hp1 | hp2 <;> rcases hkm_mod with hk1' | hk2'
      · left; rw [hk, Nat.mul_mod, hp1, hk1', one_mul, Nat.mod_eq_of_lt (by omega)]
      · right
        have hF_k : F ∣ k + 1 := Nat.dvd_of_mod_eq_zero hk2'
        have hF_p : F ∣ p - 1 := by
          have := Nat.div_add_mod p F; rw [hp1] at this; exact ⟨p / F, by omega⟩
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have : m + 1 = F * (a * k + b) := by
          have hp_le := hp.one_le
          zify [hp_le] at ha ⊢; nlinarith
        rw [this, Nat.mul_mod_right]
      · right
        have hF_p : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
        have hF_k : F ∣ k - 1 := by
          have := Nat.div_add_mod k F; rw [hk1'] at this; exact ⟨k / F, by omega⟩
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have : m + 1 = F * (a * k - b) := by
          have h1 : (p + 1) * k = F * (a * k) := by rw [ha]; ring
          have h2 : k - 1 = F * b := hb
          have h3 : m + 1 + (k - 1) = (p + 1) * k := by
            rw [hk]; zify [hk1]; ring
          have h4 : F * b ≤ F * (a * k) := by omega
          have h5 : b ≤ a * k := Nat.le_of_mul_le_mul_left h4 (by omega)
          zify [h5]; zify [hk1] at h2 h3; linarith
        rw [this, Nat.mul_mod_right]
      · left
        have hF_p : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
        have hF_k : F ∣ k + 1 := Nat.dvd_of_mod_eq_zero hk2'
        rcases hF_p with ⟨a, ha⟩; rcases hF_k with ⟨b, hb⟩
        have ha1 : 1 ≤ a := by nlinarith
        have hb1 : 1 ≤ b := by nlinarith
        have : m = 1 + F * (a * b * F - a - b) := by
          have h1 : a + b ≤ a * b * F := by nlinarith
          have hpz : (p : ℤ) = (F : ℤ) * a - 1 := by omega
          have hkz : (k : ℤ) = (F : ℤ) * b - 1 := by omega
          have hz : (m : ℤ) = 1 + (F : ℤ) * ((a : ℤ) * b * F - a - b) := by
            rw [hk]; push_cast; rw [hpz, hkz]; ring
          have hle1 : a ≤ a * b * F := by nlinarith
          have hle2 : b ≤ a * b * F - a := by omega
          have hsub : ((a * b * F - a - b : ℕ) : ℤ) = (a : ℤ) * b * F - a - b := by
            rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
          have heq_z : (m : ℤ) = ((1 + F * (a * b * F - a - b) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, hsub]; exact hz
          exact_mod_cast heq_z
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma prime_of_morr_cube {N F d invD t1 t2 : ℕ} (hN_odd : N % 2 = 1) (hN1 : 1 < N)
    (hF2 : 2 < F) (hF3 : N < (F - 1) * (F * F + 1))
    (hinvD : (d * invD) % N = 1)
    (L : List MorrItem) (hF_eq : prodMorrList L 1 = F)
    (hprimes : ∀ it ∈ L, Nat.Prime it.q)
    (hchk : checkMorrList N d L 0 1 = true)
    (hnsq : let R := (N + 1) / F; let s := R / F; let r := R % F;
      (t1 * t1 < r * r + 4 * s ∧ r * r + 4 * s < (t1 + 1) * (t1 + 1)) ∧
      (t2 * t2 < (F - r) * (F - r) + 4 * (s + 1) ∧ (F - r) * (F - r) + 4 * (s + 1) < (t2 + 1) * (t2 + 1))) :
    Nat.Prime N := by
  have hdvd : ∀ p, Nat.Prime p → p ∣ N → F ∣ p - 1 ∨ F ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L 0 1 hprimes
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk p hp hpN
    rw [hF_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  have hFN1 : F ∣ N + 1 := by
    have hfin : ∀ L' pq af, checkMorrList N d L' pq af = true → prodMorrList L' af ∣ N + 1 := by
      intro L'; induction L' with
      | nil => intro pq af hc; exact Nat.dvd_of_mod_eq_zero (nbeq_true.mp hc)
      | cons x xs ih' =>
        intro pq af hc; unfold checkMorrList at hc; simp only [Bool.and_eq_true] at hc
        exact ih' x.q _ hc.2
    rw [← hF_eq]; exact hfin L 0 1 hchk
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd N with ⟨q, hNq⟩
  have hq_gt1 : 1 < q := by
    have hne : p ≠ N := fun h => hcomp (h ▸ hp)
    have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hNq; omega
    have : q ≠ 1 := by intro h1; rw [h1, mul_one] at hNq; exact hne hNq.symm
    omega
  have hp_mod := mod_pm_one_of_all_prime hF2 p hp.one_le (fun r hr hrp => hdvd r hr (dvd_trans hrp ⟨q, hNq⟩))
  have hq_mod := mod_pm_one_of_all_prime hF2 q (by omega) (fun r hr hrq => hdvd r hr (by rw [hNq]; exact dvd_mul_of_dvd_right hrq p))
  have hpair : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u * v = N ∧ u % F = 1 ∧ (v + 1) % F = 0 := by
    rcases hp_mod with hp1 | hp2 <;> rcases hq_mod with hq1 | hq2
    · exfalso
      have hNmod : N % F = 1 := by rw [hNq, Nat.mul_mod, hp1, hq1, one_mul, Nat.mod_eq_of_lt (by omega)]
      have hN1mod : (N + 1) % F = 0 := Nat.mod_eq_zero_of_dvd hFN1
      have h2mod : (N + 1) % F = 2 := by
        rw [Nat.add_mod, hNmod, Nat.mod_eq_of_lt (by omega : 1 < F), Nat.mod_eq_of_lt hF2]
      omega
    · exact ⟨p, q, hp.one_lt, hq_gt1, hNq.symm, hp1, hq2⟩
    · exact ⟨q, p, hq_gt1, hp.one_lt, by rw [mul_comm, ← hNq], hq1, hp2⟩
    · exfalso
      have hFp : F ∣ p + 1 := Nat.dvd_of_mod_eq_zero hp2
      have hFq : F ∣ q + 1 := Nat.dvd_of_mod_eq_zero hq2
      rcases hFp with ⟨a, ha⟩; rcases hFq with ⟨b, hb⟩
      have ha1 : 1 ≤ a := by nlinarith
      have hb1 : 1 ≤ b := by nlinarith
      have hNmod : N % F = 1 := by
        have hle1 : a ≤ a * b * F := by nlinarith
        have hsum_le : a + b ≤ a * b * F := by nlinarith
        have hle2 : b ≤ a * b * F - a := by omega
        have hpz : (p : ℤ) = (F : ℤ) * a - 1 := by omega
        have hqz : (q : ℤ) = (F : ℤ) * b - 1 := by omega
        have hz : (N : ℤ) = 1 + (F : ℤ) * ((a : ℤ) * b * F - a - b) := by
          rw [hNq]; push_cast; rw [hpz, hqz]; ring
        have hsub : ((a * b * F - a - b : ℕ) : ℤ) = (a : ℤ) * b * F - a - b := by
          rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
        have hNeq_z : (N : ℤ) = ((1 + F * (a * b * F - a - b) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, hsub]; exact hz
        have hNeq : N = 1 + F * (a * b * F - a - b) := by exact_mod_cast hNeq_z
        rw [hNeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hN1mod : (N + 1) % F = 0 := Nat.mod_eq_zero_of_dvd hFN1
      have h2mod : (N + 1) % F = 2 := by
        rw [Nat.add_mod, hNmod, Nat.mod_eq_of_lt (by omega : 1 < F), Nat.mod_eq_of_lt hF2]
      omega
  rcases hpair with ⟨u, v, hu1, hv1, huv, hu_mod, hv_mod⟩
  set a := u / F
  have hu_eq : u = a * F + 1 := by
    have h1 := Nat.div_add_mod u F
    rw [hu_mod, mul_comm] at h1
    exact h1.symm
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have ha_eq0 : a = 0 := Nat.lt_one_iff.mp ha0
    rw [ha_eq0, zero_mul, zero_add] at hu_eq; omega
  rcases Nat.dvd_of_mod_eq_zero hv_mod with ⟨b, hb⟩
  have hb_pos : 1 ≤ b := by
    by_contra hb0; push Not at hb0; have : b = 0 := by omega
    rw [this, mul_zero] at hb; omega
  have hv_eq : v + 1 = b * F := by rw [mul_comm] at hb; exact hb
  have ha_lt : a < F := by
    by_contra hge; push Not at hge
    have h1 : F * F + 1 ≤ u := by
      have := Nat.mul_le_mul_right F hge; omega
    have h2 : F - 1 ≤ v := by
      have : F ≤ b * F := Nat.le_mul_of_pos_left F hb_pos; omega
    have : (F * F + 1) * (F - 1) ≤ u * v := Nat.mul_le_mul h1 h2
    rw [mul_comm (F * F + 1) (F - 1)] at this
    omega
  have hb_lt : b < F := by
    by_contra hge; push Not at hge
    have h1 : F + 1 ≤ u := by
      have : F ≤ a * F := Nat.le_mul_of_pos_left F ha_pos; omega
    have h2 : F * F - 1 ≤ v := by
      have := Nat.mul_le_mul_right F hge; omega
    have h3 : (F - 1) * (F * F + 1) ≤ (F + 1) * (F * F - 1) := by
      have hF1 : 1 ≤ F := by omega
      have hFF : 1 ≤ F * F := by nlinarith
      have hz : ((F - 1 : ℕ) : ℤ) * (F * F + 1) ≤ (F + 1 : ℤ) * ((F * F - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hF1, Nat.cast_sub hFF]; push_cast; nlinarith
      exact_mod_cast hz
    have h4 : (F + 1) * (F * F - 1) ≤ u * v := Nat.mul_le_mul h1 h2
    omega
  dsimp only at hnsq
  set R := (N + 1) / F
  have hR_mul : R * F = N + 1 := Nat.div_mul_cancel hFN1
  by_cases hab : a ≤ b
  · have hR_eq : R = a * b * F + (b - a) := by
      have h1 : (R : ℤ) * F = ((a * b * F + (b - a) : ℕ) : ℤ) * F := by
        have hN_z : (N : ℤ) = (u : ℤ) * v := by exact_mod_cast huv.symm
        have huz : (u : ℤ) = (a : ℤ) * F + 1 := by exact_mod_cast hu_eq
        have hvz : (v : ℤ) = (b : ℤ) * F - 1 := by
          have : (v : ℤ) + 1 = (b : ℤ) * F := by exact_mod_cast hv_eq
          linarith
        have hRz : (R : ℤ) * F = (N : ℤ) + 1 := by exact_mod_cast hR_mul
        rw [Nat.cast_add, Nat.cast_sub hab]; push_cast
        linear_combination hRz + hN_z + huz * (v : ℤ) + ((a : ℤ) * F + 1) * hvz
      have hFne : (F : ℤ) ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hFne h1
    have hba_lt : b - a < F := by omega
    have hs_eq : R / F = a * b := by
      rw [hR_eq, show a * b * F + (b - a) = (b - a) + F * (a * b) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hba_lt, zero_add]
    have hr_eq : R % F = b - a := by
      rw [hR_eq, show a * b * F + (b - a) = (b - a) + F * (a * b) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hba_lt]
    rw [hs_eq, hr_eq] at hnsq
    have hsq : (a + b) * (a + b) = (b - a) * (b - a) + 4 * (a * b) := by
      have hz : ((a + b) * (a + b) : ℤ) = ((b - a : ℕ) : ℤ) * ((b - a : ℕ) : ℤ) + 4 * ((a : ℤ) * b) := by
        rw [Nat.cast_sub hab]; ring
      exact_mod_cast hz
    exact not_sq_of_between hnsq.1.1 hnsq.1.2 (a + b) hsq
  · have hba : b < a := by omega
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hR_eq : R = (a * b - 1) * F + (F + b - a) := by
      have h1 : (R : ℤ) * F = (((a * b - 1) * F + (F + b - a) : ℕ) : ℤ) * F := by
        have hN_z : (N : ℤ) = (u : ℤ) * v := by exact_mod_cast huv.symm
        have huz : (u : ℤ) = (a : ℤ) * F + 1 := by exact_mod_cast hu_eq
        have hvz : (v : ℤ) = (b : ℤ) * F - 1 := by
          have : (v : ℤ) + 1 = (b : ℤ) * F := by exact_mod_cast hv_eq
          linarith
        have hRz : (R : ℤ) * F = (N : ℤ) + 1 := by exact_mod_cast hR_mul
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab1, Nat.cast_sub (show a ≤ F + b by omega)]
        push_cast
        linear_combination hRz + hN_z + huz * (v : ℤ) + ((a : ℤ) * F + 1) * hvz
      have hFne : (F : ℤ) ≠ 0 := by positivity
      exact_mod_cast mul_right_cancel₀ hFne h1
    have hrem_lt : F + b - a < F := by omega
    have hs_eq : R / F = a * b - 1 := by
      rw [hR_eq, show (a * b - 1) * F + (F + b - a) = (F + b - a) + F * (a * b - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
    have hr_eq : R % F = F + b - a := by
      rw [hR_eq, show (a * b - 1) * F + (F + b - a) = (F + b - a) + F * (a * b - 1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    rw [hs_eq, hr_eq] at hnsq
    have hFsub : F - (F + b - a) = a - b := by omega
    have hs1 : a * b - 1 + 1 = a * b := by omega
    rw [hFsub, hs1] at hnsq
    have hsq : (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by
      have hz : ((a + b) * (a + b) : ℤ) = ((a - b : ℕ) : ℤ) * ((a - b : ℕ) : ℤ) + 4 * ((a : ℤ) * b) := by
        rw [Nat.cast_sub (show b ≤ a by omega)]; ring
      exact_mod_cast hz
    exact not_sq_of_between hnsq.2.1 hnsq.2.2 (a + b) hsq

private lemma prime_of_comb {N F1 F2 M r0 fuel d invD : ℕ}
    (hN_odd : N % 2 = 1) (hN1 : 1 < N) (hF1_pos : 0 < F1)
    (hM_eq : ∀ x : ℤ, (F1 : ℤ) ∣ x → (F2 : ℤ) ∣ x → (M : ℤ) ∣ x)
    (hM2 : N < M * M)
    (hinvD : (d * invD) % N = 1)
    (L1 : List (ℕ × ℕ × ℕ × ℕ)) (hF1_eq : prodFList L1 1 = F1)
    (hfuel : div256Zero fuel (N - 1) = true)
    (hprimes1 : ∀ x ∈ L1, Nat.Prime x.1)
    (hchk1 : checkPockList N fuel L1 0 1 = true)
    (L2 : List MorrItem) (hF2_eq : prodMorrList L2 1 = F2)
    (hprimes2 : ∀ it ∈ L2, Nat.Prime it.q)
    (hchk2 : checkMorrList N d L2 0 1 = true)
    (hr0 : (2 < Nat.gcd F1 F2) ∨
      (r0 < M ∧ r0 % F1 = 1 % F1 ∧ (r0 + 1) % F2 = 0 ∧ (r0 ≤ 1 ∨ N % r0 ≠ 0))) :
    Nat.Prime N := by
  have hdvd1 : ∀ p, Nat.Prime p → p ∣ N → F1 ∣ p - 1 := by
    intro p hp hpN; rw [← hF1_eq]
    exact checkPockList_dvd_pred hN1 hfuel L1 0 1 hprimes1 (fun _ _ _ => one_dvd _)
      (fun _ _ => Nat.coprime_one_left _) hchk1 p hp hpN
  have hdvd2 : ∀ p, Nat.Prime p → p ∣ N → F2 ∣ p - 1 ∨ F2 ∣ p + 1 := by
    intro p hp hpN
    have h := checkMorrList_dvd_pm hN_odd hN1 hinvD L2 0 1 hprimes2
      (fun _ _ _ => ⟨fun _ => one_dvd _, fun _ => one_dvd _⟩)
      (fun _ _ => Nat.coprime_one_left _) hchk2 p hp hpN
    rw [hF2_eq] at h
    by_cases hs : IsSquare (d : ZMod p)
    · exact Or.inl (h.1 hs)
    · exact Or.inr (h.2 hs)
  by_contra hcomp
  set p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hsq : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  have hp_lt_M : p < M := by nlinarith
  have h1 : F1 ∣ p - 1 := hdvd1 p hp (Nat.minFac_dvd N)
  rcases hdvd2 p hp (Nat.minFac_dvd N) with h2 | h2
  · have hM_p1 : (M : ℤ) ∣ ((p - 1 : ℕ) : ℤ) :=
      hM_eq _ (Int.ofNat_dvd.mpr h1) (Int.ofNat_dvd.mpr h2)
    have hM_nat : M ∣ p - 1 := Int.ofNat_dvd.mp hM_p1
    have : M ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hM_nat
    omega
  · rcases hr0 with hg2 | ⟨hr0_lt, hr0_1, hr0_2, hr0_ndvd⟩
    · have hg_dvd1 : Nat.gcd F1 F2 ∣ p - 1 := dvd_trans (Nat.gcd_dvd_left F1 F2) h1
      have hg_dvd2 : Nat.gcd F1 F2 ∣ p + 1 := dvd_trans (Nat.gcd_dvd_right F1 F2) h2
      have hg_dvd_two : Nat.gcd F1 F2 ∣ 2 := by
        have hsub := Nat.dvd_sub hg_dvd2 hg_dvd1
        have hp1 := hp.one_le
        rwa [show p + 1 - (p - 1) = 2 by omega] at hsub
      have := Nat.le_of_dvd (by norm_num) hg_dvd_two
      omega
    · have hF1_diff : (F1 : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := by
        rcases h1 with ⟨a, ha⟩
        have hr1 : r0 = F1 * (r0 / F1) + 1 % F1 := by
          have hdiv := Nat.div_add_mod r0 F1; rw [hr0_1] at hdiv; exact hdiv.symm
        by_cases hF1_eq1 : F1 = 1
        · rw [hF1_eq1]; exact one_dvd _
        · have h1m : 1 % F1 = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m] at hr1
          refine ⟨(a : ℤ) - (r0 / F1 : ℕ), ?_⟩
          have hpz : (p : ℤ) - 1 = (F1 : ℤ) * a := by
            have hp1 := hp.one_le
            have : ((p - 1 : ℕ) : ℤ) = (F1 : ℤ) * a := by exact_mod_cast ha
            rwa [Nat.cast_sub hp1, Nat.cast_one] at this
          have hr0z : (r0 : ℤ) = (F1 : ℤ) * (r0 / F1 : ℕ) + 1 := by exact_mod_cast hr1
          linarith
      have hF2_diff : (F2 : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := by
        rcases h2 with ⟨a, ha⟩
        rcases Nat.dvd_of_mod_eq_zero hr0_2 with ⟨b, hb⟩
        refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
        have hpz : (p : ℤ) + 1 = (F2 : ℤ) * a := by exact_mod_cast ha
        have hr0z : (r0 : ℤ) + 1 = (F2 : ℤ) * b := by exact_mod_cast hb
        linarith
      have hM_diff : (M : ℤ) ∣ (p : ℤ) - (r0 : ℤ) := hM_eq _ hF1_diff hF2_diff
      rcases hM_diff with ⟨k, hk⟩
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      have hpr0 : p = r0 := by omega
      rw [← hpr0] at hr0_ndvd
      rcases hr0_ndvd with hle1 | hndvd
      · have := hp.two_le; omega
      · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd N))

private lemma bezout_lcm_dvd {F1 F2 M g a1 a2 u v : ℕ}
    (h1 : F1 = g * a1) (h2 : F2 = g * a2) (hM : M = g * a1 * a2)
    (hbez : u * a1 = 1 + v * a2 ∨ v * a2 = 1 + u * a1)
    {x : ℤ} (hx1 : (F1 : ℤ) ∣ x) (hx2 : (F2 : ℤ) ∣ x) : (M : ℤ) ∣ x := by
  rcases hx1 with ⟨k1, hk1⟩
  rcases hx2 with ⟨k2, hk2⟩
  have h1z : (F1 : ℤ) = (g : ℤ) * a1 := by exact_mod_cast h1
  have h2z : (F2 : ℤ) = (g : ℤ) * a2 := by exact_mod_cast h2
  have hMz : (M : ℤ) = (g : ℤ) * a1 * a2 := by exact_mod_cast hM
  rw [h1z] at hk1; rw [h2z] at hk2; rw [hMz]
  rcases hbez with hb | hb
  · have hbz : (u : ℤ) * a1 = 1 + (v : ℤ) * a2 := by exact_mod_cast hb
    refine ⟨(u : ℤ) * k2 - (v : ℤ) * k1, ?_⟩
    linear_combination (u : ℤ) * a1 * hk2 - (v : ℤ) * a2 * hk1 - x * hbz
  · have hbz : (v : ℤ) * a2 = 1 + (u : ℤ) * a1 := by exact_mod_cast hb
    refine ⟨(v : ℤ) * k1 - (u : ℤ) * k2, ?_⟩
    linear_combination (v : ℤ) * a2 * hk1 - (u : ℤ) * a1 * hk2 - x * hbz

private lemma witness_of_cert {n b P : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b)
    (tbl : List (ℕ × ℕ)) (hchk : checkDivTbl n b tbl = true)
    (hval : lookupVal tbl n = P) (hp : Nat.Prime P) :
    ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic n b (b - 1 : ℕ)) := by
  refine ⟨b, hb, ?_⟩
  rw [homCyclotomic_eq_of_checkDivTbl hn hb hchk, hval]
  exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

private lemma lt_of_nblt {a b : ℕ} (h : Nat.blt a b = true) : a < b := nblt_true.mp h
private lemma ne_of_nbeq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := nbeq_false.mp h


-- ### 6. Verified primality certificate DAG and witnesses for `2 ≤ n ≤ 100`

private lemma pr_0 : Nat.Prime 2 := prime_of_isSmallPrime rfl
private lemma pr_1 : Nat.Prime 3 := prime_of_isSmallPrime rfl
private lemma pr_2 : Nat.Prime 5 := prime_of_isSmallPrime rfl
private lemma pr_3 : Nat.Prime 7 := prime_of_isSmallPrime rfl
private lemma pr_4 : Nat.Prime 11 := prime_of_isSmallPrime rfl
private lemma pr_5 : Nat.Prime 13 := prime_of_isSmallPrime rfl
private lemma pr_6 : Nat.Prime 17 := prime_of_isSmallPrime rfl
private lemma pr_7 : Nat.Prime 19 := prime_of_isSmallPrime rfl
private lemma pr_8 : Nat.Prime 23 := prime_of_isSmallPrime rfl
private lemma pr_9 : Nat.Prime 29 := prime_of_isSmallPrime rfl
private lemma pr_10 : Nat.Prime 31 := prime_of_isSmallPrime rfl
private lemma pr_11 : Nat.Prime 37 := prime_of_isSmallPrime rfl
private lemma pr_12 : Nat.Prime 41 := prime_of_isSmallPrime rfl
private lemma pr_13 : Nat.Prime 43 := prime_of_isSmallPrime rfl
private lemma pr_14 : Nat.Prime 47 := prime_of_isSmallPrime rfl
private lemma pr_15 : Nat.Prime 53 := prime_of_isSmallPrime rfl
private lemma pr_16 : Nat.Prime 59 := prime_of_isSmallPrime rfl
private lemma pr_17 : Nat.Prime 61 := prime_of_isSmallPrime rfl
private lemma pr_18 : Nat.Prime 67 := prime_of_isSmallPrime rfl
private lemma pr_19 : Nat.Prime 73 := prime_of_isSmallPrime rfl
private lemma pr_20 : Nat.Prime 79 := prime_of_isSmallPrime rfl
private lemma pr_21 : Nat.Prime 89 := prime_of_isSmallPrime rfl
private lemma pr_22 : Nat.Prime 97 := prime_of_isSmallPrime rfl
private lemma pr_23 : Nat.Prime 103 := prime_of_isSmallPrime rfl
private lemma pr_24 : Nat.Prime 107 := prime_of_isSmallPrime rfl
private lemma pr_25 : Nat.Prime 109 := prime_of_isSmallPrime rfl
private lemma pr_26 : Nat.Prime 127 := prime_of_isSmallPrime rfl
private lemma pr_27 : Nat.Prime 131 := prime_of_isSmallPrime rfl
private lemma pr_28 : Nat.Prime 139 := prime_of_isSmallPrime rfl
private lemma pr_29 : Nat.Prime 151 := prime_of_isSmallPrime rfl
private lemma pr_30 : Nat.Prime 163 := prime_of_isSmallPrime rfl
private lemma pr_31 : Nat.Prime 181 := prime_of_isSmallPrime rfl
private lemma pr_32 : Nat.Prime 223 := prime_of_isSmallPrime rfl
private lemma pr_33 : Nat.Prime 241 := prime_of_isSmallPrime rfl
private lemma pr_34 : Nat.Prime 257 := prime_of_isSmallPrime rfl
private lemma pr_35 : Nat.Prime 293 := prime_of_isSmallPrime rfl
private lemma pr_36 : Nat.Prime 311 := prime_of_isSmallPrime rfl
private lemma pr_37 : Nat.Prime 313 := prime_of_isSmallPrime rfl
private lemma pr_38 : Nat.Prime 331 := prime_of_isSmallPrime rfl
private lemma pr_39 : Nat.Prime 353 := prime_of_isSmallPrime rfl
private lemma pr_40 : Nat.Prime 397 := prime_of_isSmallPrime rfl
private lemma pr_41 : Nat.Prime 409 := prime_of_isSmallPrime rfl
private lemma pr_42 : Nat.Prime 463 := prime_of_isSmallPrime rfl
private lemma pr_43 : Nat.Prime 577 := prime_of_isSmallPrime rfl
private lemma pr_44 : Nat.Prime 683 := prime_of_isSmallPrime rfl
private lemma pr_45 : Nat.Prime 709 := prime_of_isSmallPrime rfl
private lemma pr_46 : Nat.Prime 881 := prime_of_isSmallPrime rfl
private lemma pr_47 : Nat.Prime 919 := prime_of_isSmallPrime rfl
private lemma pr_48 : Nat.Prime 953 := prime_of_isSmallPrime rfl
private lemma pr_49 : Nat.Prime 1091 := prime_of_isSmallPrime rfl
private lemma pr_50 : Nat.Prime 1123 := prime_of_isSmallPrime rfl
private lemma pr_51 : Nat.Prime 1151 := prime_of_isSmallPrime rfl
private lemma pr_52 : Nat.Prime 1249 := prime_of_isSmallPrime rfl
private lemma pr_53 : Nat.Prime 1429 := prime_of_isSmallPrime rfl
private lemma pr_54 : Nat.Prime 1453 := prime_of_isSmallPrime rfl
private lemma pr_55 : Nat.Prime 1531 := prime_of_isSmallPrime rfl
private lemma pr_56 : Nat.Prime 1607 := prime_of_isSmallPrime rfl
private lemma pr_57 : Nat.Prime 1741 := prime_of_isSmallPrime rfl
private lemma pr_58 : Nat.Prime 1747 := prime_of_isSmallPrime rfl
private lemma pr_59 : Nat.Prime 1861 := prime_of_isSmallPrime rfl
private lemma pr_60 : Nat.Prime 1979 := prime_of_isSmallPrime rfl
private lemma pr_61 : Nat.Prime 2521 := prime_of_isSmallPrime rfl
private lemma pr_62 : Nat.Prime 2539 := prime_of_isSmallPrime rfl
private lemma pr_63 : Nat.Prime 2731 := prime_of_isSmallPrime rfl
private lemma pr_64 : Nat.Prime 2749 := prime_of_isSmallPrime rfl
private lemma pr_65 : Nat.Prime 2957 := prime_of_isSmallPrime rfl
private lemma pr_66 : Nat.Prime 3119 := prime_of_isSmallPrime rfl
private lemma pr_67 : Nat.Prime 3923 := prime_of_isSmallPrime rfl
private lemma pr_68 : Nat.Prime 4289 := prime_of_isSmallPrime rfl
private lemma pr_69 : Nat.Prime 4621 := prime_of_isSmallPrime rfl
private lemma pr_70 : Nat.Prime 5393 := prime_of_isSmallPrime rfl
private lemma pr_71 : Nat.Prime 5419 := prime_of_isSmallPrime rfl
private lemma pr_72 : Nat.Prime 6163 := prime_of_isSmallPrime rfl
private lemma pr_73 : Nat.Prime 7963 := prime_of_isSmallPrime rfl
private lemma pr_74 : Nat.Prime 8191 := prime_of_isSmallPrime rfl
private lemma pr_75 : Nat.Prime 9547 := prime_of_isSmallPrime rfl

private lemma pr_76 : Nat.Prime 15401 :=
  prime_of_pock_cube (F := 56) (fuel := 2) (t := 50) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 3, 7700), (7, 1, 2, 2703)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_77 : Nat.Prime 17807 :=
  prime_of_pock_cube (F := 29) (fuel := 2) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(29, 1, 2, 11829)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_9) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_78 : Nat.Prime 18251 :=
  prime_of_pock_cube (F := 73) (fuel := 2) (t := 30) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(73, 1, 2, 2194)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_19) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_79 : Nat.Prime 21737 :=
  prime_of_pock_cube (F := 88) (fuel := 2) (t := 70) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 3, 10868), (11, 1, 2, 7760)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_4) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_80 : Nat.Prime 26849 :=
  prime_of_pock_cube (F := 32) (fuel := 2) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 5, 3, 13424)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_0) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_81 : Nat.Prime 27953 :=
  prime_of_pock_sq (F := 1747) (fuel := 2) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1747, 1, 2, 21279)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_58) rfl
private lemma pr_82 : Nat.Prime 30803 :=
  prime_of_pock_sq (F := 15401) (fuel := 2) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(15401, 1, 2, 10268)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_76) rfl
private lemma pr_83 : Nat.Prime 31223 :=
  prime_of_pock_cube (F := 67) (fuel := 2) (t := 63) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(67, 1, 2, 30435)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_18) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_84 : Nat.Prime 34297 :=
  prime_of_pock_sq (F := 1429) (fuel := 2) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1429, 1, 2, 22836)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_53) rfl
private lemma pr_85 : Nat.Prime 43691 :=
  prime_of_pock_cube (F := 85) (fuel := 2) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 1, 3, 11099), (17, 1, 2, 9709)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_6) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_86 : Nat.Prime 47779 :=
  prime_of_pock_sq (F := 7963) (fuel := 2) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(7963, 1, 2, 3792)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_73) rfl
private lemma pr_87 : Nat.Prime 53699 :=
  prime_of_pock_sq (F := 26849) (fuel := 2) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(26849, 1, 2, 17900)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_80) rfl
private lemma pr_88 : Nat.Prime 58171 :=
  prime_of_pock_cube (F := 42) (fuel := 2) (t := 39) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 29085), (3, 1, 2, 37853), (7, 1, 2, 49362)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_89 : Nat.Prime 61681 :=
  prime_of_pock_cube (F := 48) (fuel := 2) (t := 35) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 17, 30840), (3, 1, 3, 27024)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_1) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_90 : Nat.Prime 62467 :=
  prime_of_pock_cube (F := 58) (fuel := 2) (t := 31) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 31233), (29, 1, 2, 25868)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_9) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_91 : Nat.Prime 65537 :=
  prime_of_pock_sq (F := 65536) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 16, 3, 32768)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_0) rfl
private lemma pr_92 : Nat.Prime 65551 :=
  prime_of_pock_cube (F := 57) (fuel := 3) (t := 4) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 3, 64396), (19, 1, 2, 29001)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_7) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_93 : Nat.Prime 75503 :=
  prime_of_pock_sq (F := 5393) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5393, 1, 2, 67696)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_70) rfl
private lemma pr_94 : Nat.Prime 109507 :=
  prime_of_pock_sq (F := 18251) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(18251, 1, 2, 50408)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_78) rfl
private lemma pr_95 : Nat.Prime 130423 :=
  prime_of_pock_sq (F := 21737) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(21737, 1, 2, 60036)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_79) rfl
private lemma pr_96 : Nat.Prime 131071 :=
  prime_of_pock_cube (F := 51) (fuel := 3) (t := 14) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 3, 94682), (17, 1, 2, 513)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_6) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_97 : Nat.Prime 137791 :=
  prime_of_pock_cube (F := 90) (fuel := 3) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 68895), (3, 2, 3, 135553), (5, 1, 2, 108850)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_2) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_98 : Nat.Prime 151007 :=
  prime_of_pock_sq (F := 75503) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(75503, 1, 2, 50336)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_93) rfl
private lemma pr_99 : Nat.Prime 166841 :=
  prime_of_pock_cube (F := 215) (fuel := 3) (t := 130) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 1, 3, 46509), (43, 1, 2, 102037)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_13) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_100 : Nat.Prime 174763 :=
  prime_of_pock_cube (F := 63) (fuel := 3) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 2, 11, 27894), (7, 1, 3, 54890)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_101 : Nat.Prime 205783 :=
  prime_of_pock_sq (F := 34297) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(34297, 1, 2, 16332)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_84) rfl
private lemma pr_102 : Nat.Prime 218513 :=
  prime_of_pock_cube (F := 112) (fuel := 3) (t := 46) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 3, 109256), (7, 1, 2, 76549)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_103 : Nat.Prime 240263 :=
  prime_of_pock_cube (F := 67) (fuel := 3) (t := 31) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(67, 1, 2, 8881)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_18) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_104 : Nat.Prime 257561 :=
  prime_of_pock_cube (F := 235) (fuel := 3) (t := 155) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 1, 3, 53622), (47, 1, 2, 246189)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_14) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_105 : Nat.Prime 262657 :=
  prime_of_pock_sq (F := 513) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 3, 2, 175275), (19, 1, 3, 226764)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_7) rfl
private lemma pr_106 : Nat.Prime 320923 :=
  prime_of_pock_cube (F := 81) (fuel := 3) (t := 72) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 4, 2, 214137)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_1) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_107 : Nat.Prime 369181 :=
  prime_of_pock_cube (F := 140) (fuel := 3) (t := 116) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 184590), (5, 1, 2, 261204), (7, 1, 2, 227188)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_108 : Nat.Prime 480527 :=
  prime_of_pock_sq (F := 240263) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(240263, 1, 2, 160176)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_103) rfl
private lemma pr_109 : Nat.Prime 524287 :=
  prime_of_pock_cube (F := 133) (fuel := 3) (t := 84) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(7, 1, 3, 439504), (19, 1, 2, 515965)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_7) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_110 : Nat.Prime 599479 :=
  prime_of_pock_cube (F := 93) (fuel := 3) (t := 23) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 199143), (31, 1, 3, 41367)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_10) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_111 : Nat.Prime 600823 :=
  prime_of_pock_cube (F := 261) (fuel := 3) (t := 213) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 2, 2, 268418), (29, 1, 2, 550666)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_9) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_112 : Nat.Prime 906043 :=
  prime_of_pock_sq (F := 151007) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(151007, 1, 2, 158198)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_98) rfl
private lemma pr_113 : Nat.Prime 966583 :=
  prime_of_pock_sq (F := 53699) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(53699, 1, 2, 652814)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_87) rfl
private lemma pr_114 : Nat.Prime 1044587 :=
  prime_of_pock_cube (F := 409) (fuel := 3) (t := 99) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(409, 1, 2, 171489)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_41) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_115 : Nat.Prime 1051139 :=
  prime_of_pock_sq (F := 47779) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(47779, 1, 2, 554839)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_86) rfl
private lemma pr_116 : Nat.Prime 1095071 :=
  prime_of_pock_sq (F := 109507) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(109507, 1, 2, 672243)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_94) rfl
private lemma pr_117 : Nat.Prime 1304231 :=
  prime_of_pock_sq (F := 130423) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(130423, 1, 2, 1068373)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_95) rfl
private lemma pr_118 : Nat.Prime 1377911 :=
  prime_of_pock_sq (F := 137791) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(137791, 1, 2, 255917)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_97) rfl
private lemma pr_119 : Nat.Prime 1455767 :=
  prime_of_pock_cube (F := 118) (fuel := 3) (t := 61) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 5, 727883), (59, 1, 2, 347052)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_16) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_120 : Nat.Prime 1540151 :=
  prime_of_pock_sq (F := 30803) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(30803, 1, 2, 1005414)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_82) rfl
private lemma pr_121 : Nat.Prime 1545367 :=
  prime_of_pock_sq (F := 257561) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(257561, 1, 2, 269826)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_104) rfl
private lemma pr_122 : Nat.Prime 1679281 :=
  prime_of_pock_cube (F := 240) (fuel := 3) (t := 35) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 11, 839640), (3, 1, 2, 268155), (5, 1, 2, 1166287)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_2) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_123 : Nat.Prime 1935827 :=
  prime_of_pock_sq (F := 31223) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(31223, 1, 2, 296815)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_83) rfl
private lemma pr_124 : Nat.Prime 2190143 :=
  prime_of_pock_sq (F := 1095071) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1095071, 1, 2, 730048)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_116) rfl
private lemma pr_125 : Nat.Prime 2796203 :=
  prime_of_pock_cube (F := 178) (fuel := 3) (t := 40) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 1398101), (89, 1, 3, 2790320)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_21) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_126 : Nat.Prime 3866333 :=
  prime_of_pock_sq (F := 966583) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(966583, 1, 2, 3350822)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_113) rfl
private lemma pr_127 : Nat.Prime 7275479 :=
  prime_of_pock_cube (F := 262) (fuel := 3) (t := 258) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 7, 3637739), (131, 1, 2, 3341534)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_27) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_128 : Nat.Prime 8352709 :=
  prime_of_pock_cube (F := 273) (fuel := 3) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 3, 2781687), (7, 1, 2, 2810889), (13, 1, 2, 1350763)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_129 : Nat.Prime 9234079 :=
  prime_of_pock_cube (F := 258) (fuel := 3) (t := 185) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 4617039), (3, 1, 3, 213673), (43, 1, 2, 1249181)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_13) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_130 : Nat.Prime 9391691 :=
  prime_of_pock_cube (F := 385) (fuel := 3) (t := 138) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 1, 2, 4706293), (7, 1, 2, 8461928), (11, 1, 2, 7255955)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_4) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_131 : Nat.Prime 10075687 :=
  prime_of_pock_sq (F := 1679281) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1679281, 1, 2, 7996577)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_122) rfl
private lemma pr_132 : Nat.Prime 11023289 :=
  prime_of_pock_sq (F := 1377911) (fuel := 3) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1377911, 1, 2, 7175945)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_118) rfl
private lemma pr_133 : Nat.Prime 13896143 :=
  prime_of_pock_cube (F := 1339) (fuel := 3) (t := 1004) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(13, 1, 2, 456040), (103, 1, 2, 7575144)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rw [List.mem_singleton.mp hx]; exact pr_23) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_134 : Nat.Prime 15790321 :=
  prime_of_pock_cube (F := 315) (fuel := 3) (t := 34) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 2, 3, 5662557), (5, 1, 3, 13979445), (7, 1, 2, 11146108)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_135 : Nat.Prime 18837001 :=
  prime_of_pock_cube (F := 504) (fuel := 4) (t := 77) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 11, 9418500), (3, 2, 2, 10922), (7, 1, 3, 2691412)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_136 : Nat.Prime 22366891 :=
  prime_of_pock_cube (F := 315) (fuel := 4) (t := 127) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 2, 3, 22364160), (5, 1, 3, 9505216), (7, 1, 3, 4886278)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_137 : Nat.Prime 29583121 :=
  prime_of_pock_cube (F := 336) (fuel := 4) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 11, 14791560), (3, 1, 2, 16521525), (7, 1, 2, 18202744)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_138 : Nat.Prime 30217981 :=
  prime_of_pock_cube (F := 780) (fuel := 4) (t := 520) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 15108990), (3, 1, 5, 28818949), (5, 1, 2, 551845), (13, 1, 2, 18411426)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_139 : Nat.Prime 40302749 :=
  prime_of_pock_sq (F := 10075687) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(10075687, 1, 2, 2686850)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_131) rfl
private lemma pr_140 : Nat.Prime 41432641 :=
  prime_of_pock_cube (F := 960) (fuel := 4) (t := 918) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 6, 7, 20716320), (3, 1, 2, 5233020), (5, 1, 2, 5368370)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_2) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_141 : Nat.Prime 43802861 :=
  prime_of_pock_sq (F := 2190143) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2190143, 1, 2, 37109001)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_124) rfl
private lemma pr_142 : Nat.Prime 61814681 :=
  prime_of_pock_sq (F := 1545367) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1545367, 1, 2, 13703871)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_121) rfl
private lemma pr_143 : Nat.Prime 72788351 :=
  prime_of_pock_sq (F := 1455767) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1455767, 1, 2, 13199724)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_119) rfl
private lemma pr_144 : Nat.Prime 145576703 :=
  prime_of_pock_sq (F := 72788351) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(72788351, 1, 2, 48525568)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_143) rfl
private lemma pr_145 : Nat.Prime 196917841 :=
  prime_of_pock_cube (F := 720) (fuel := 4) (t := 615) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 11, 98458920), (3, 2, 2, 126262669), (5, 1, 2, 99330907)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_2) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_146 : Nat.Prime 208125523 :=
  prime_of_pock_sq (F := 1051139) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1051139, 1, 2, 77900013)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_115) rfl
private lemma pr_147 : Nat.Prime 234776411 :=
  prime_of_pock_cube (F := 1265) (fuel := 4) (t := 903) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 1, 2, 211048127), (11, 1, 2, 167391246), (23, 1, 3, 207609299)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rw [List.mem_singleton.mp hx]; exact pr_8) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_148 : Nat.Prime 255797413 :=
  prime_of_pock_cube (F := 1572) (fuel := 4) (t := 804) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 127898706), (3, 1, 2, 222390808), (131, 1, 2, 80259634)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_27) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_149 : Nat.Prime 262817167 :=
  prime_of_pock_sq (F := 43802861) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(43802861, 1, 2, 196069950)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_141) rfl
private lemma pr_150 : Nat.Prime 313968931 :=
  prime_of_pock_cube (F := 930) (fuel := 4) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 156984465), (3, 1, 2, 294534465), (5, 1, 2, 252619919), (31, 1, 2, 7684257)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_10) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_151 : Nat.Prime 377604937 :=
  prime_of_pock_cube (F := 4104) (fuel := 4) (t := 1720) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 5, 188802468), (3, 3, 2, 49904806), (19, 1, 2, 147657148)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_7) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_152 : Nat.Prime 480172109 :=
  prime_of_pock_sq (F := 9234079) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(9234079, 1, 2, 411694686)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_129) rfl
private lemma pr_153 : Nat.Prime 626752201 :=
  prime_of_pock_sq (F := 1044587) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1044587, 1, 2, 559898322)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_114) rfl
private lemma pr_154 : Nat.Prime 715827883 :=
  prime_of_pock_cube (F := 1302) (fuel := 4) (t := 344) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 357913941), (3, 1, 5, 665198305), (7, 1, 3, 552255240), (31, 1, 2, 381774871)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_10) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_155 : Nat.Prime 1002593101 :=
  prime_of_pock_cube (F := 1668) (fuel := 4) (t := 593) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 501296550), (3, 1, 5, 467627826), (139, 1, 2, 106032677)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_28) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_156 : Nat.Prime 2147483647 :=
  prime_of_pock_cube (F := 1386) (fuel := 4) (t := 1247) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 1073741823), (3, 2, 5, 1642991068), (7, 1, 3, 678693448), (11, 1, 3, 1763801231)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_4) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_157 : Nat.Prime 2414250301 :=
  prime_of_pock_cube (F := 2100) (fuel := 4) (t := 941) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 1207125150), (3, 1, 2, 2286153667), (5, 2, 5, 565197328), (7, 1, 2, 133664780)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_158 : Nat.Prime 2817316933 :=
  prime_of_pock_sq (F := 234776411) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(234776411, 1, 2, 263499972)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_147) rfl
private lemma pr_159 : Nat.Prime 3250255669 :=
  prime_of_pock_cube (F := 4289) (fuel := 4) (t := 2947) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(4289, 1, 2, 682891200)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_68) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_160 : Nat.Prime 4205074673 :=
  prime_of_pock_sq (F := 262817167) (fuel := 4) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(262817167, 1, 2, 2392596695)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_149) rfl
private lemma pr_161 : Nat.Prime 4278255361 :=
  prime_of_pock_cube (F := 3840) (fuel := 4) (t := 527) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 8, 11, 2139127680), (3, 1, 3, 4189671065), (5, 1, 2, 2563623834)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_2) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_162 : Nat.Prime 11159356577 :=
  prime_of_pock_cube (F := 2749) (fuel := 5) (t := 1898) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2749, 1, 2, 136211787)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_64) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_163 : Nat.Prime 11269267733 :=
  prime_of_pock_sq (F := 2817316933) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2817316933, 1, 2, 9766698702)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_158) rfl
private lemma pr_164 : Nat.Prime 11794919231 :=
  prime_of_pock_sq (F := 11023289) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(11023289, 1, 2, 8953085557)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_132) rfl
private lemma pr_165 : Nat.Prime 35927061463 :=
  prime_of_pock_cube (F := 41337) (fuel := 5) (t := 1048) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 3, 2, 30615685534), (1531, 1, 2, 33346134247)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_55) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_166 : Nat.Prime 50460896077 :=
  prime_of_pock_sq (F := 4205074673) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(4205074673, 1, 2, 38101365243)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_160) rfl
private lemma pr_167 : Nat.Prime 66745282421 :=
  prime_of_pock_cube (F := 4405) (fuel := 5) (t := 3366) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 1, 2, 14619292536), (881, 1, 2, 11587309937)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_46) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_168 : Nat.Prime 77787881659 :=
  prime_of_pock_sq (F := 480172109) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(480172109, 1, 2, 42367963610)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_152) rfl
private lemma pr_169 : Nat.Prime 83441974621 :=
  prime_of_pock_cube (F := 11769) (fuel := 5) (t := 5041) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 17187527557), (3923, 1, 2, 46775805039)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_67) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_170 : Nat.Prime 134473349011 :=
  prime_of_pock_cube (F := 7098) (fuel := 5) (t := 675) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 67236674505), (3, 1, 3, 127124809406), (7, 1, 2, 62735532095), (13, 2, 2, 22445927429)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_171 : Nat.Prime 171286683251 :=
  prime_of_pock_sq (F := 40302749) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(40302749, 1, 2, 116965248226)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_139) rfl
private lemma pr_172 : Nat.Prime 179265994321 :=
  prime_of_pock_cube (F := 11760) (fuel := 5) (t := 2746) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 11, 89632997160), (3, 1, 2, 62675408702), (5, 1, 2, 136947707042), (7, 2, 2, 116502891926)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_3) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_173 : Nat.Prime 204521695561 :=
  prime_of_pock_cube (F := 6552) (fuel := 5) (t := 1420) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 11, 102260847780), (3, 2, 2, 9626483876), (7, 1, 5, 105194572584), (13, 1, 2, 93286822555)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_174 : Nat.Prime 392943879511 :=
  prime_of_pock_cube (F := 7665) (fuel := 5) (t := 1162) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 5, 49628070159), (5, 1, 2, 10672236348), (7, 1, 2, 161255905268), (73, 1, 2, 143608071757)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_19) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_175 : Nat.Prime 504608960771 :=
  prime_of_pock_sq (F := 50460896077) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(50460896077, 1, 2, 459228682774)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_166) rfl
private lemma pr_176 : Nat.Prime 541203384023 :=
  prime_of_pock_cube (F := 14398) (fuel := 5) (t := 10008) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 5, 270601692011), (23, 1, 2, 18669729669), (313, 1, 2, 504535257575)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_8; rw [List.mem_singleton.mp hx]; exact pr_37) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_177 : Nat.Prime 614671002901 :=
  prime_of_pock_cube (F := 14425) (fuel := 5) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(5, 2, 3, 225765439948), (577, 1, 2, 349128805276)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_43) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_178 : Nat.Prime 696438947153 :=
  prime_of_pock_sq (F := 145576703) (fuel := 5) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(145576703, 1, 2, 308600679634)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_144) rfl
private lemma pr_179 : Nat.Prime 1440528320401 :=
  prime_of_pock_cube (F := 15600) (fuel := 6) (t := 5156) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 17, 720264160200), (3, 1, 2, 526065075050), (5, 2, 2, 1226190251609), (13, 1, 2, 1410552299974)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_180 : Nat.Prime 1914069896149 :=
  prime_of_pock_cube (F := 28797) (fuel := 6) (t := 4206) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 1523819779248), (29, 1, 2, 117149930051), (331, 1, 2, 28152945410)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_9; rw [List.mem_singleton.mp hx]; exact pr_38) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_181 : Nat.Prime 2932031007403 :=
  prime_of_pock_cube (F := 16383) (fuel := 6) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 3, 1415826714131), (43, 1, 2, 2045619679645), (127, 1, 3, 821682259146)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_13; rw [List.mem_singleton.mp hx]; exact pr_26) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_182 : Nat.Prime 4363953127297 :=
  prime_of_pock_cube (F := 18669) (fuel := 6) (t := 18102) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 5, 1664058510465), (7, 2, 2, 3112276648924), (127, 1, 3, 4256467697879)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_26) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_183 : Nat.Prime 4432676798593 :=
  prime_of_pock_cube (F := 18963) (fuel := 6) (t := 16044) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 2, 3, 1318630429302), (7, 2, 2, 1256508922715), (43, 1, 3, 3052431025080)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_13) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_184 : Nat.Prime 10052678938039 :=
  prime_of_pock_cube (F := 22517) (fuel := 6) (t := 3844) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(11, 1, 3, 2418291950755), (23, 1, 2, 9095279346109), (89, 1, 3, 747360112689)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_8; rw [List.mem_singleton.mp hx]; exact pr_21) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_185 : Nat.Prime 12788622637243 :=
  prime_of_pock_sq (F := 11159356577) (fuel := 6) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(11159356577, 1, 2, 8151545640516)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_162) rfl
private lemma pr_186 : Nat.Prime 13003609785709 :=
  prime_of_pock_cube (F := 600823) (fuel := 6) (t := 13367) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(600823, 1, 2, 9003640518817)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_111) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_187 : Nat.Prime 13528921548413 :=
  prime_of_pock_cube (F := 35359) (fuel := 6) (t := 31687) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(19, 1, 2, 10100136053309), (1861, 1, 2, 11805581551031)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rw [List.mem_singleton.mp hx]; exact pr_59) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_188 : Nat.Prime 17372707576729 :=
  prime_of_pock_cube (F := 32347) (fuel := 6) (t := 15980) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(7, 1, 2, 13215908938958), (4621, 1, 2, 8168371392087)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_69) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_189 : Nat.Prime 68629840493971 :=
  prime_of_pock_sq (F := 11269267733) (fuel := 6) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(11269267733, 1, 2, 25637713281706)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_163) rfl
private lemma pr_190 : Nat.Prime 106471574188981 :=
  prime_of_pock_cube (F := 60060) (fuel := 6) (t := 22520) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 53235787094490), (3, 1, 2, 18971060058171), (5, 1, 3, 52105598058094), (7, 1, 2, 32998401098555), (11, 1, 2, 31372342370854), (13, 1, 2, 57053264177554)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_191 : Nat.Prime 145295143558111 :=
  prime_of_pock_cube (F := 57330) (fuel := 6) (t := 34984) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 72647571779055), (3, 2, 5, 46909184148494), (5, 1, 2, 116346092857727), (7, 2, 3, 136867762895406), (13, 1, 2, 79784368984937)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rw [List.mem_singleton.mp hx]; exact pr_5) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_192 : Nat.Prime 254032544894327 :=
  prime_of_pock_sq (F := 66745282421) (fuel := 6) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(66745282421, 1, 2, 227150017819121)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_167) rfl
private lemma pr_193 : Nat.Prime 1282861452271981 :=
  prime_of_pock_cube (F := 196653) (fuel := 7) (t := 104343) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 595384883605611), (65551, 1, 2, 108630144426886)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rw [List.mem_singleton.mp hx]; exact pr_92) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_194 : Nat.Prime 12298948341153569 :=
  prime_of_pock_cube (F := 305504) (fuel := 7) (t := 106664) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 5, 3, 6149474170576784), (9547, 1, 2, 5485126361579149)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_75) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_195 : Nat.Prime 12804709994238949 :=
  prime_of_pock_cube (F := 249868) (fuel := 7) (t := 219821) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 6402354997119474), (62467, 1, 2, 2050116773351098)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_90) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_196 : Nat.Prime 13687209658048181 :=
  prime_of_pock_cube (F := 480527) (fuel := 7) (t := 28883) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(480527, 1, 2, 9187117035387268)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_108) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_197 : Nat.Prime 103911691734684541 :=
  prime_of_pock_cube (F := 885780) (fuel := 8) (t := 16587) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 51955845867342270), (3, 2, 2, 62696454851498776), (5, 1, 2, 84035159099052358), (7, 1, 2, 51759363391343033), (19, 1, 2, 30374186814753943), (37, 1, 2, 55550592165909782)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rw [List.mem_singleton.mp hx]; exact pr_11) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_198 : Nat.Prime 581283643249112959 :=
  prime_of_pock_sq (F := 13528921548413) (fuel := 8) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(13528921548413, 1, 3, 279719292469137159)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_187) rfl
private lemma pr_199 : Nat.Prime 658812288653553079 :=
  prime_of_pock_cube (F := 926838) (fuel := 8) (t := 0) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 329406144326776539), (3, 2, 5, 439208193151529935), (11, 1, 3, 435622519974829411), (31, 1, 2, 302933573086910506), (151, 1, 3, 598264030256278438)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_10; rw [List.mem_singleton.mp hx]; exact pr_29) rfl (Or.inl (lt_of_nblt rfl))
private lemma pr_200 : Nat.Prime 750093367182454717 :=
  prime_of_pock_sq (F := 1914069896149) (fuel := 8) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1914069896149, 1, 2, 636311751285743573)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_180) rfl
private lemma pr_201 : Nat.Prime 777809294098524691 :=
  prime_of_pock_cube (F := 1133670) (fuel := 8) (t := 289032) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 388904647049262345), (3, 1, 3, 768858397577340932), (5, 1, 2, 320492059903711517), (23, 1, 2, 703365592068194464), (31, 1, 2, 547277351511154157), (53, 1, 2, 169507456956989071)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_8; rcases List.mem_cons.mp hx with rfl | hx; exact pr_10; rw [List.mem_singleton.mp hx]; exact pr_15) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_202 : Nat.Prime 2305843009213693951 :=
  prime_of_pock_cube (F := 1551550) (fuel := 8) (t := 777556) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 1152921504606846975), (5, 2, 3, 1487139318895294354), (7, 1, 3, 1816900818634230541), (11, 1, 3, 188460807465984984), (13, 1, 3, 443514988549772056), (31, 1, 3, 42235654463646013)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rw [List.mem_singleton.mp hx]; exact pr_10) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_203 : Nat.Prime 8037383607237646741 :=
  prime_of_pock_cube (F := 2018580) (fuel := 8) (t := 260857) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 4018691803618823370), (3, 1, 2, 4067249710947114101), (5, 1, 2, 6360889746900716880), (17, 1, 2, 1443555353593199509), (1979, 1, 2, 876332542505232498)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rw [List.mem_singleton.mp hx]; exact pr_60) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_204 : Nat.Prime 9520972806333758431 :=
  prime_of_pock_cube (F := 2851206) (fuel := 8) (t := 876116) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 4760486403166879215), (3, 1, 5, 2866364288922936509), (17, 1, 2, 1228511485192353060), (27953, 1, 3, 7075288739826388580)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rw [List.mem_singleton.mp hx]; exact pr_81) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_205 : Nat.Prime 18263712835003367041 :=
  prime_of_pock_cube (F := 4874880) (fuel := 8) (t := 3327832) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 7, 11, 9131856417501683520), (3, 1, 2, 12540670521249761168), (5, 1, 5, 11390650459802799480), (2539, 1, 2, 6948980885146360145)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rw [List.mem_singleton.mp hx]; exact pr_62) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_206 : Nat.Prime 20728082811027490541 :=
  prime_of_pock_cube (F := 10304860) (fuel := 9) (t := 8357968) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 10364041405513745270), (5, 1, 2, 11844436333310476054), (29, 1, 2, 7024427057219568527), (109, 1, 2, 17187749984387126863), (163, 1, 2, 17544068901428303906)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_9; rcases List.mem_cons.mp hx with rfl | hx; exact pr_25; rw [List.mem_singleton.mp hx]; exact pr_30) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_207 : Nat.Prime 39887043356464715011 :=
  prime_of_pock_cube (F := 3871654) (fuel := 9) (t := 2265164) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 19943521678232357505), (1935827, 1, 2, 24338465183562828039)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rw [List.mem_singleton.mp hx]; exact pr_123) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_208 : Nat.Prime 2698559459340638836021 :=
  prime_of_pock_cube (F := 40028820) (fuel := 9) (t := 35869740) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 1349279729670319418010), (3, 1, 2, 25641821202282137304), (5, 1, 2, 1936920763623411878476), (13, 1, 2, 287639910012135410516), (19, 1, 2, 1815762321225446904784), (37, 1, 2, 1437776156483669029034), (73, 1, 2, 428139864442938453062)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rcases List.mem_cons.mp hx with rfl | hx; exact pr_11; rw [List.mem_singleton.mp hx]; exact pr_19) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_209 : Nat.Prime 57259083067102682911601 :=
  prime_of_pock_cube (F := 66751984) (fuel := 10) (t := 55712120) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 3, 28629541533551341455800), (13, 1, 2, 51414281441392321375467), (320923, 1, 2, 13349182525888386952756)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rw [List.mem_singleton.mp hx]; exact pr_106) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_210 : Nat.Prime 65080399597976812271041 :=
  prime_of_pock_cube (F := 57395520) (fuel := 10) (t := 46538506) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 6, 11, 32540199798988406135520), (3, 3, 2, 14475549114259784046065), (5, 1, 2, 47968332573774560733228), (7, 1, 5, 42854736277720991062379), (13, 1, 2, 27667625037116168828086), (73, 1, 2, 45500841010760393041707)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rw [List.mem_singleton.mp hx]; exact pr_19) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_211 : Nat.Prime 3227583554592234525864529 :=
  prime_of_pock_cube (F := 516099056) (fuel := 11) (t := 297417194) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 7, 1613791777296117262932264), (11, 1, 2, 1833111567183093364453397), (17, 1, 2, 251159126841789309338976), (181, 1, 2, 1234450351310079193165035), (953, 1, 2, 2317414624518298311400694)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rcases List.mem_cons.mp hx with rfl | hx; exact pr_31; rw [List.mem_singleton.mp hx]; exact pr_48) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_212 : Nat.Prime 19383245658672820642055731 :=
  prime_of_pock_cube (F := 288121674) (fuel := 11) (t := 60104579) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 9691622829336410321027865), (3, 1, 5, 1721705614952540499826068), (53, 1, 2, 19137516064906493995075666), (906043, 1, 2, 15869226709095313622934704)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_15; rw [List.mem_singleton.mp hx]; exact pr_112) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_213 : Nat.Prime 37029774028471231409836573 :=
  prime_of_pock_cube (F := 992079843) (fuel := 11) (t := 109531063) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 26743004932963138665085719), (1607, 1, 2, 35695085495865432283867260), (205783, 1, 2, 28046676908831539649020519)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_56; rw [List.mem_singleton.mp hx]; exact pr_101) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_214 : Nat.Prime 198070760803185630083903713 :=
  prime_of_pock_sq (F := 39887043356464715011) (fuel := 11) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(39887043356464715011, 1, 2, 111132140610518030307524333)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_207) rfl
private lemma pr_215 : Nat.Prime 618970019642690137449562111 :=
  prime_of_pock_cube (F := 1643853930) (fuel := 12) (t := 887181316) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 309485009821345068724781055), (3, 1, 3, 506765450104870728657326410), (5, 1, 3, 196335676983865041949097171), (17, 1, 3, 570814061337708581128981630), (23, 1, 3, 557984695038896280754479956), (353, 1, 3, 58661271094879545045137225), (397, 1, 3, 9839915298784167385888915)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rcases List.mem_cons.mp hx with rfl | hx; exact pr_8; rcases List.mem_cons.mp hx with rfl | hx; exact pr_39; rw [List.mem_singleton.mp hx]; exact pr_40) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_216 : Nat.Prime 1524701381426552440213278229 :=
  prime_of_pock_cube (F := 1153521603) (fuel := 12) (t := 840574466) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 2, 3, 1434654977341027999816641777), (13, 1, 2, 1189372344884416208911552164), (29, 1, 2, 163896305834642524933165039), (109, 1, 2, 726357134015795294193131466), (3119, 1, 2, 1189262397753424783120870258)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_9; rcases List.mem_cons.mp hx with rfl | hx; exact pr_25; rw [List.mem_singleton.mp hx]; exact pr_66) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_217 : Nat.Prime 2812970053502758433657564101 :=
  prime_of_pock_cube (F := 2072529900) (fuel := 12) (t := 1966954158) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 1406485026751379216828782050), (3, 2, 11, 1191703972819764654644324486), (5, 2, 2, 1916656330460405429371498851), (7, 1, 3, 2802785543379169231811172284), (61, 1, 2, 718259752556931880260195885), (5393, 1, 2, 1995662458499676126406974520)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_17; rw [List.mem_singleton.mp hx]; exact pr_70) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_218 : Nat.Prime 14130386091162273752461387579 :=
  prime_of_pock_cube (F := 2812102482) (fuel := 12) (t := 23198084) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 7065193045581136876230693789), (3, 1, 5, 4740416036852817220247240977), (7, 1, 5, 9823276211632844374344702152), (1151, 1, 2, 6366023978023075322155972209), (58171, 1, 2, 5943407860552128954995512052)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_51; rw [List.mem_singleton.mp hx]; exact pr_88) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_219 : Nat.Prime 1136791005963704961126617632861 :=
  prime_of_pock_cube (F := 13014175140) (fuel := 13) (t := 5044483216) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 568395502981852480563308816430), (3, 2, 2, 954817872932795890025804724797), (5, 1, 2, 781077455059127948801834161391), (29, 1, 2, 14677684982810823915214198653), (67, 1, 2, 74786318371242211771716389695), (127, 1, 2, 580564196279697582494085242857), (293, 1, 2, 474136826841823291722758395601)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_9; rcases List.mem_cons.mp hx with rfl | hx; exact pr_18; rcases List.mem_cons.mp hx with rfl | hx; exact pr_26; rw [List.mem_singleton.mp hx]; exact pr_35) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_220 : Nat.Prime 3512911982806776822251393039617 :=
  prime_of_pock_sq (F := 1524701381426552440213278229) (fuel := 13) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1524701381426552440213278229, 1, 2, 1889119959630754138622493650220)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_216) rfl
private lemma pr_221 : Nat.Prime 112262966836983595934123293523053 :=
  prime_of_pock_cube (F := 163115731548) (fuel := 14) (t := 73650450352) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 56131483418491797967061646761526), (3, 2, 2, 50712578830159259575421461820676), (7, 1, 2, 90209993049766765525632417742013), (11, 1, 2, 4967055990442530926408082806637), (73, 1, 2, 51500755921863201788453861018861), (463, 1, 2, 67058756236911369807832470206148), (1741, 1, 2, 4404238956505741093076285702712)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_19; rcases List.mem_cons.mp hx with rfl | hx; exact pr_42; rw [List.mem_singleton.mp hx]; exact pr_57) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_222 : Nat.Prime 324655982360131189201878297940633 :=
  prime_of_pock_cube (F := 186927321672) (fuel := 14) (t := 106391511058) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 5, 162327991180065594600939148970316), (3, 4, 2, 251105336396283885272316852195758), (7, 1, 2, 68500017546847915002457442868160), (13, 1, 2, 317088417964052019407118827214025), (19, 1, 2, 77884454016029264151937203472286), (166841, 1, 2, 253536293981689711757835177551362)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rw [List.mem_singleton.mp hx]; exact pr_99) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_223 : Nat.Prime 44487435359130133495783012898708551 :=
  prime_of_pock_sq (F := 37029774028471231409836573) (fuel := 15) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(37029774028471231409836573, 1, 2, 34169233069510594246618811510153041)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_213) rfl
private lemma pr_224 : Nat.Prime 104562501624050785062991687387764787 :=
  prime_of_pock_cube (F := 333618915754403) (fuel := 15) (t := 26372054043505) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1304231, 1, 2, 27869343386299525899660450117007051), (255797413, 1, 2, 4273691217313378171739717218446135)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_117; rw [List.mem_singleton.mp hx]; exact pr_148) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_225 : Nat.Prime 171376383980637617190527666550190183 :=
  prime_of_pock_cube (F := 46540253655131) (fuel := 15) (t := 24865718246449) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1540151, 1, 2, 10001190668982379601252664078715349), (30217981, 1, 2, 156751668384519546866337904506520652)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_120; rw [List.mem_singleton.mp hx]; exact pr_138) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_226 : Nat.Prime 2509500038977218841511800497306354889 :=
  prime_of_pock_sq (F := 104562501624050785062991687387764787) (fuel := 16) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(104562501624050785062991687387764787, 1, 2, 1695101801235312291340978015335654668)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_224) rfl
private lemma pr_227 : Nat.Prime 8424017433171240891977248251809576417 :=
  prime_of_pock_cube (F := 13003609785709) (fuel := 16) (t := 10581320737198) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(13003609785709, 1, 2, 1754960740095166280916712422957123826)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_186) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_228 : Nat.Prime 22848927770602490949544291670470656338659 :=
  prime_of_pock_sq (F := 171376383980637617190527666550190183) (fuel := 17) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(171376383980637617190527666550190183, 1, 2, 3712707478011872400496080239560871639881)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_225) rfl
private lemma pr_229 : Nat.Prime 329436107885151445793405522810959204658401 :=
  prime_of_pock_cube (F := 12298948341153569) (fuel := 18) (t := 9782206412114392) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(12298948341153569, 1, 2, 158840485574390695643967138159424623144097)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_194) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_230 : Nat.Prime 6590599572364310754708781174055787590785141 :=
  prime_of_pock_sq (F := 2509500038977218841511800497306354889) (fuel := 18) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2509500038977218841511800497306354889, 1, 2, 2655901804717219695315727590463647095291250)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_226) rfl
private lemma pr_231 : Nat.Prime 142133298618336378740831753973647476840304101 :=
  prime_of_pock_cube (F := 561731373148572) (fuel := 19) (t := 433299645381796) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 2, 2, 71066649309168189370415876986823738420152050), (3, 2, 2, 28291343043670815006190155430750028193728102), (11, 1, 2, 132701901016667346652731885808884394856084910), (17, 1, 2, 142046320829719525284485791644576372990975370), (83441974621, 1, 2, 30314822437341303387315191350388974455009492)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rw [List.mem_singleton.mp hx]; exact pr_169) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_232 : Nat.Prime 15317219145562376081550047688356004494367709873 :=
  prime_of_pock_cube (F := 3229861589853008) (fuel := 20) (t := 2408888793978861) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 5, 7658609572781188040775023844178002247183854936), (11, 1, 2, 4242158548626671274655523075795069045719057508), (61, 1, 2, 1800068444903063873909251452265837335540324002), (103, 1, 2, 4622298886940996720940989991150051547722756077), (311, 1, 2, 3072592120343735200918428184084390103154592613), (9391691, 1, 2, 8247588178622249856228332597957978999118240194)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_17; rcases List.mem_cons.mp hx with rfl | hx; exact pr_23; rcases List.mem_cons.mp hx with rfl | hx; exact pr_36; rw [List.mem_singleton.mp hx]; exact pr_130) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_233 : Nat.Prime 9217867695532213598164653679560528994154523814001 :=
  prime_of_morr_cube (F := 37217025176959446) (d := 3) (invD := 3072622565177404532721551226520176331384841271334) (t1 := 25167538066152227) (t2 := 12049487110807220)
    rfl (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    rfl [⟨2, 1, 2, 1, [(6, 1351, 780), (20127, 4082804988715201508033044145050196282495370369207, 5337559778251490362192344687572875186779079818108), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 7410860005081203097606997669481520156268790535584, 223450273329099792879652194710189493059122766145), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 9217867695532213598164653679560528994154523814000, 0, [(3, 26, 15), (10063, 532309090560836472390102922913329198248605428529, 9078639117183477426992709347001464713815287235901), (48597, 434601026146868856470927527961920477231408976401, 8264802125746756969740611354643900142169014362401), (26654, 6296349757316575109893383147203479903258881404936, 6924066089562184252753295135502430978749984684987), (46025, 6412045185934989620592122423649680446596988515089, 5081927253296219271341935452237438232397870031541), (6553, 6353975948399844487600381207999216353251195830199, 2872219904042574100620681215676926245249233193012), (20248, 2227867198089707973597248749714189302068102390729, 2567672326885006538428448937438541628532144378157), (19040, 1205998673574693598826094590140245116475311362832, 1571853737213090106638912252704062212323575367633), (16206, 3919103875411093503343344614349107193857553434733, 6046938159896908622742158320622840274142741766226), (30563, 5979989027451747844452394418253900089678234063356, 7416909845508078495711778800614800168361396539495), (13369, 9217867695532213598164653679560528994154523814000, 0)], false, 4608933847766106799082326839780264497077261907000⟩, ⟨3, 1, 4254400474861021660691378621335628766532857144925, 5672533966481362214255171495114171688710476193232, [(6, 3537849524994135913069180180001972264907309668595, 3569921411426511421436628983941498258980791978060), (20127, 1504142829131046699018744645251615367940545945462, 2119012306649290149381099538989019474598732011428), (31658, 3272410379339746884512302152255287954377254009302, 740515333823923098277756104902773261841227911645), (53309, 2329386357871526617789616222393971855521220333756, 4210631135859372899389260067296490501020952977243), (26514, 3603559907467080663144814766287288349801528119183, 1321267217505755193387151791743849155898940428505), (13106, 8738688079608833063743598734860944326829994470128, 1852064105572753924599254642422001352207860521660), (40496, 9154758673939343191665097317609616891195648244327, 5382349055905848680657779935237228668017158847738), (38080, 8380094088936222306417656827112731413359306257028, 6896950094106045700540281447491584721155221506565), (32412, 9154080243447495838723129620591739694797556600201, 2332843068497664110706296468236711651945249962465), (61126, 2035877222609266249274580054217472020952509778379, 8935542068113530484627370631893140201673855869260), (26738, 1, 0)], 4608933847766106799082326839780264497077261907000, 6854933277973349412902731737495325498429116998247, [(2, 2509005408251371748612864315146652862314249085471, 7363385437259460566581232229234742095922252750831), (6709, 271931987769760574035846930238246573290146108009, 486607046542486096266855502953128035296153482614), (10552, 3637948119758384659690250842392034789157338701212, 7491528650100185022875963029650621316677068773615), (61460, 6671651421564724444718502102301052121257209998606, 5976140083133942061883010664346347246349252342034), (30683, 8238963664194793514981449392164019354087889830628, 8741227583206546018989560012373506238148152115847), (26214, 958082762150787707152905859340670077962212996126, 4069868554297531913041785886972980182369265101984), (13498, 4351830482563299918031005329943674756967366966589, 7191701260605538268338244319549576616448968728168), (56384, 2223266793286132718500327195470682212118227570173, 1809719085886088069613264439610982351777028497435), (10804, 1586203916601491859607336961855214682584087470692, 4021374488491715692585678618628761915931806145521), (20375, 5206167052240913598195082390366512180717291894599, 7457632619318816616285874892195359382334268166564), (30758, 4608933847766106799082326839780264497077261907000, 6854933277973349412902731737495325498429116998247)], true, 233869974703243142883034088700284988747103449015⟩, ⟨7, 1, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 7355522695523678320966056023332234175818301765896, 6981137692198820591352676120352215754637479716728, [(59049, 7940478833225406689694646991629234313892942629856, 9073896315524181779351462300077403977504064353514), (4522, 8850927451259570988171058381343326462257002735005, 4228492902750391666520557383212165191673333093001), (45064, 8345074710703075699480109020127327593036491376808, 273558268950808570154422497296677129584793703808), (50599, 1870151958538283973865679414078055930857158601536, 6593241445886295478965855331658059455264830737450), (11234, 9100652867652824158832235306274202540412035489392, 1181603549919712696900665560238176798968143681954), (43234, 675567040580583584155689315025053649939512232433, 8270698702144064248173777022025326285773252881216), (24164, 5806449952257823147445800465138664298242537750428, 2887424301895655384739274782153682861475175169491), (42079, 5434255177262016556294428417912953707155006089579, 484438644870096056299749423363969704761399047801), (36819, 2264593043674493454914385931662865097932476991965, 4762064436489272294794196437462341416163890496362), (13182, 7355522695523678320966056023332234175818301765896, 6981137692198820591352676120352215754637479716728)], true, 5062633366745528569840739204658586908971563055919⟩, ⟨13, 2, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 522671961707917698808278160738468933528447110411, 7753785111149241544423010710125385067478156947693, [(31795, 3225956102014625836390798094753145719073049122234, 8397138339344147046373062681133714597602725010365), (42765, 1556235664868612856765808920623112732972620767028, 8746663069464791051475658496241151610890587382230), (9141, 1572137996469857827339012586300943586192488343409, 3951889190691439303461188270601419816151471239526), (62534, 2846759820796580328577242330162550834043300673537, 4491232890660294295612432163637711050580014063898), (21173, 8099432034616877039048576452393416211902197112007, 2336088348857491568242851540784121545345049150033), (8156, 4856980497392730799625036091127078552074903847926, 1236258539469830985276160722219547263254747783263), (23094, 897863671951054543970624242154465485022893099119, 4900565256506278368611959627111056864722308244202), (12575, 652314492599010179927755537851102790230518263410, 3982266704512849855894946294104646418167145332721), (50073, 3182476453860802879453807247030328686384158560869, 2028551120228239822216460647118817287043486086816), (7098, 522671961707917698808278160738468933528447110411, 7753785111149241544423010710125385067478156947693)], true, 4857044463504221609560846402991576010380334607685⟩, ⟨53, 1, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 4725969862667640676990381110430249219954197252692, 1190431846347594470496958309078819395548612715734, [(7798, 7028981343030113384379661305480394650865579818220, 3640156694647576294264514981120921279511434153013), (61187, 5822216347606311365587094068066691415009111327206, 1579049542291691667744465784758848313012885680895), (14607, 8382645472529058372664203582672991248771580769126, 3951034647279470185021857785286400865109794396313), (42542, 1318305845017319926316255915965159342275410218928, 4162794219255439447753194301976111557579581471136), (15085, 4354366801080579632001850642473548686042162167303, 9170052924665855285578159127426491951961332671045), (41569, 3861457980952787737927229971882198542139949655508, 6515480403809045546886137152782681994293743915709), (34104, 374609433124288630643968403345300104767893600245, 5835873699467609341149007364207726912816732058266), (50072, 8393547254296838405794539057153634477189663740399, 719255860439825555153920299084169668818274025611), (45668, 7095779027679953416070255748626682965200456677569, 8751746429127971228297000421923232714226487900352), (22762, 4725969862667640676990381110430249219954197252692, 1190431846347594470496958309078819395548612715734)], true, 3490397244493888959183045906232647483879022080879⟩, ⟨79, 1, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 530276952464597795558483271158939816324808921034, 8469176478195460721186747593336831857720781626458, [(5232, 8447583153175780554889208299833427837642305358193, 3517264653994759841255966158729401043140782119925), (12844, 8583628268272495184955597710528927599212965947469, 6714223286676623280107675040248640437890381723896), (18925, 2311021238601324361871936761743118311534758270681, 5570105693924318384896640709392471709096179053047), (21904, 355094368182473408134896644069959851113526874735, 7651083598533451354308953576379672067039048478191), (28371, 8537700294710564599068552315683867206160528739864, 795434012542344430798446672506815056260473106029), (17933, 5879262196237793365366802083615354759715425612634, 2543590571078340706909488549876405185198332965490), (37812, 8743308707271774715575472356844636017987300733346, 1886472891815685547116201944466319814265519153815), (43547, 7493921836561975156684839654610221048798842607335, 4055322920275942771283717210164899635903709767072), (59673, 190188683462802654452007181426593178060490154398, 4875255361300643156455366412959206624928869595967), (12782, 530276952464597795558483271158939816324808921034, 8469176478195460721186747593336831857720781626458)], true, 3351887396910886797493391370653772916177515964229⟩, ⟨919, 1, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 4880498898496855419863522788173077195936533482971, 6846918082294125021317933315741124284829553956140, [(449, 718735021271562743557792209777466188250425064698, 9160253731226639642230174194906699096679725505029), (50808, 5287507740410498713576617495399703246798299920962, 3369331207890576291345144575953246564681845179571), (52686, 8144200163559412304883598952311954355706868061706, 6630023967978310227384221808245659017428446344120), (31620, 4274035137851162632650953828441928502658810269813, 3450866070337248080269552339082939099818652754510), (12993, 1206070987964297341314504175829347311458391972296, 4756710532424009593213153867550260330142210898734), (6533, 7098907252543436182565274464322113543100319443557, 8939134852362995819287240816311887367965756295671), (31775, 9005445893977654714127556771842359017166040638685, 6435828753144335219071823218276381200736594953455), (26777, 1046637604230369368894556027135215412786989653483, 192491866196513512104332723893916053842004837245), (24954, 1239992889105922581420924125842687378513477710158, 2132565475533288395508201332215693311243976738517), (33118, 4880498898496855419863522788173077195936533482971, 6846918082294125021317933315741124284829553956140)], true, 7794597387211535545934128234333151520003290598459⟩, ⟨1091, 1, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 8942540998458215889242741088886798617512944492058, 7486001929017097177338265057431920560770840752825, [(378, 6260735932595219490772952746710327637439039263369, 4473024164552649057039438293421966540431121296145), (56794, 4175874421185879027472921833443642100794750797630, 1928861196984907272244932066724532554053943521144), (55553, 4992673328971019362338890606287677626497640719723, 9201908316526429227586334983516428616873668658663), (15041, 5825829388941105280370984779405183782516496590836, 7491991218004387480111061257141542922781277074488), (47046, 5570373481629765483509149116050415679519451446506, 4009583408400235676213412795202355736436899382668), (36559, 7300395353942148058929437652200138569012563996668, 8718541188182190036613875841724337254442130320857), (30970, 6715467630842974325202241483509309565731512835303, 8426364251839901180763160575340861001833386443217), (51088, 8592828118194975618801151710192161127129483745716, 8048908897572330779700994915832880585433511882710), (60365, 675017326081238494066694187834295429451115921961, 9073412342771176618283791949123596107279807641575), (63398, 8942540998458215889242741088886798617512944492058, 7486001929017097177338265057431920560770840752825)], true, 1217207664048772302121210914588910258789495185828⟩, ⟨1249, 1, 9217867695532213598164653679560528994154523813999, 9217867695532213598164653679560528994154523814000, [(6, 1351, 780), (20127, 5135062706817012090131609534510332711659153444794, 3880307917280723235972308991987653807375443995893), (31658, 620511640809531075325651300392838827733593777774, 8511299867693826665954544915604856896450975200838), (53309, 1807007690451010500557656010079008837885733278417, 8994417422203113805285001484850339501095401047856), (26514, 472752234802566125812813275625899133115423465263, 2723909991026282912389982893169528430358632838227), (13106, 3275875293780247631189408020683463420446366076439, 3571075635738502602244350800880477041530581360184), (40496, 3080462939909489744274116849061879171930324636275, 2163614002325603446791374678671378476688375858873), (38080, 6422143500340268300548950747591831190643011793144, 837584889311358111413203124417501492544117963737), (32412, 7322146291141786431044712494444850639747392027919, 2919257214779654570859091845703443497243967118252), (61126, 6625266615931781038475278543430118925348110063121, 7518242277988807745483524519282901355881256850428), (26738, 1, 0)], 9187035526594045102290890085116901157436622173025, 6207473049776911344823940094119113927000181734989, [(330, 2517193846680939329207974823464594083746912895163, 4659596218642269210635529007414856923540226913400), (61573, 2820760542072906823098667145000306672414588038559, 9005050378035442235306348241970941983322030993166), (37244, 5674300851799326901418251667815625782422829630095, 1811449926618329216642232034672223813121412478188), (30296, 5242437754778482621652642377872969783004841571735, 8467543516990821996624860318088959991583024973488), (56783, 7745430384871887615866638933884741914409253413251, 9069934620035445438221491944857795975780128329930), (57278, 7090396845724832902250434091261664917930685943045, 9101555810059926758027395825558937653737549482998), (2654, 2158043589046661702703655682737337734420535225434, 6723268316458868742712685011909028119203538763419), (1809, 6214136620362249354645268802513358972901145304063, 8876386970067971312851571182451435840133248529717), (62751, 4360115478955510639224564710285731879498122380487, 896541530765623684027508239631714792946913316995), (33970, 9187035526594045102290890085116901157436622173025, 6207473049776911344823940094119113927000181734989)], true, 3176220017514003897054570880364143720486276418357⟩] rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_15; rcases List.mem_cons.mp hx with rfl | hx; exact pr_20; rcases List.mem_cons.mp hx with rfl | hx; exact pr_47; rcases List.mem_cons.mp hx with rfl | hx; exact pr_49; rw [List.mem_singleton.mp hx]; exact pr_52) rfl ⟨⟨lt_of_nblt rfl, lt_of_nblt rfl⟩, ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩⟩
private lemma pr_234 : Nat.Prime 23281107599963914158092134715810592289776661639573 :=
  prime_of_pock_sq (F := 8424017433171240891977248251809576417) (fuel := 21) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(8424017433171240891977248251809576417, 1, 2, 12661862549694320361151860911704790250091102542387)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_227) rfl
private lemma pr_235 : Nat.Prime 97826691280555978743982752616179477865483404255601 :=
  prime_of_pock_cube (F := 58331176991326800) (fuel := 21) (t := 5363306005629056) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 4, 19, 48913345640277989371991376308089738932741702127800), (3, 2, 2, 16300062909802970098312319378128285630608134582787), (5, 2, 2, 15559268595262500026267594305203423555290608798061), (11, 1, 2, 57773897591659264358930335371060186362653220669633), (41, 1, 2, 33044647550984569199518525304207074271586178705180), (35927061463, 1, 2, 62687905128043929016579337717262755665073563088620)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_12; rw [List.mem_singleton.mp hx]; exact pr_165) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_236 : Nat.Prime 6276482038188522836005459181734410187865751801271201 :=
  prime_of_pock_cube (F := 210384747651746976) (fuel := 22) (t := 138359155959862550) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 5, 17, 3138241019094261418002729590867205093932875900635600), (3, 1, 2, 3834206067250238538181426350197191704673635972158763), (7, 1, 2, 2158788442451147256148211704577791183104380863206803), (11, 1, 2, 2566458080887549597217246655145532076053729094133911), (19, 1, 2, 763097880349735931969973804081194577015205893093544), (127, 1, 2, 131032957335265816031888415809148065558339611721164), (11794919231, 1, 2, 2115530961173130712861256761076451198295968593945233)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rcases List.mem_cons.mp hx with rfl | hx; exact pr_26; rw [List.mem_singleton.mp hx]; exact pr_164) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_237 : Nat.Prime 22137406298265966315641393147750228275603823278911109 :=
  prime_of_pock_cube (F := 499383689775319011) (fuel := 22) (t := 9033887823163338) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 7198743550698477709990663207438693064496799428614202), (13, 1, 2, 9248766487612409066126009063190630719658806047090498), (12804709994238949, 1, 2, 4634064647498071424992706310770380984939753284484974)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rw [List.mem_singleton.mp hx]; exact pr_195) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_238 : Nat.Prime 8812983841405941219468590980145032854004986416334996439 :=
  prime_of_pock_sq (F := 22848927770602490949544291670470656338659) (fuel := 23) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(22848927770602490949544291670470656338659, 1, 2, 532239835472146452811540695533280764416651653219535671)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_228) rfl
private lemma pr_239 : Nat.Prime 8991708222394321573627001620174283236263672596382073849 :=
  prime_of_pock_cube (F := 2241126656876640456) (fuel := 23) (t := 1614292283906421124) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 23, 4495854111197160786813500810087141618131836298191036924), (3, 5, 5, 4978666920241887254694140758362811446390611285682554814), (7, 1, 2, 4088526235271900765081812729600323344342863246305937077), (11, 1, 5, 3003755774869197751473590720646355781895675824826236141), (17, 1, 2, 4066751204625054086407609056377109453999401228127681193), (37, 1, 2, 2737924516689301890117049954102986629156370536717687901), (97, 1, 2, 4460790962750670735193101546852243308997803489596725200), (1123, 1, 2, 8642290860476559712073955666656069474645112935861733826), (218513, 1, 2, 8755705111080668795802777843009622910526127104707709160)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_4; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rcases List.mem_cons.mp hx with rfl | hx; exact pr_11; rcases List.mem_cons.mp hx with rfl | hx; exact pr_22; rcases List.mem_cons.mp hx with rfl | hx; exact pr_50; rw [List.mem_singleton.mp hx]; exact pr_102) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_240 : Nat.Prime 418364165757172442919546303805118823151668308251259902807 :=
  prime_of_pock_cube (F := 8435234807163067638) (fuel := 24) (t := 5172880417455474650) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 209182082878586221459773151902559411575834154125629951403), (3, 1, 2, 41617002797071864956222938846722671538196418609230998901), (7, 1, 2, 134947774455023074567727784319910182015689172255085881034), (23, 1, 2, 339641518933313310150220472507543281179563911877491146968), (43, 2, 2, 411243043646651157077618379628319486315772053352580814391), (1453, 1, 2, 252451296510640230782394732653831709380982971095259587544), (3250255669, 1, 2, 281572826562153807609697022281588328470981526351494290501)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_8; rcases List.mem_cons.mp hx with rfl | hx; exact pr_13; rcases List.mem_cons.mp hx with rfl | hx; exact pr_54; rw [List.mem_singleton.mp hx]; exact pr_159) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_241 : Nat.Prime 114867606414015793728780533209145917205659365404867510184121 :=
  prime_of_pock_cube (F := 54678219149890731720) (fuel := 25) (t := 19778258727627104547) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 3, 17, 57433803207007896864390266604572958602829682702433755092060), (3, 1, 2, 62732025061719069736846352430692823598002610001701782251400), (5, 1, 7, 37373076288515433941818548218250621700554775239341951210635), (13, 1, 2, 74274210969699231711223418296232991922519441984963439612413), (19, 1, 2, 75167358155994611355948761174328604417561301567205146802547), (37, 1, 2, 68415058039366808997188661949818162181025061044385947103907), (223, 2, 2, 39506150575887793068001585980939015865796973478823198407468), (1002593101, 1, 2, 56386386791717308423892321262928846189544612986811889758767)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rcases List.mem_cons.mp hx with rfl | hx; exact pr_11; rcases List.mem_cons.mp hx with rfl | hx; exact pr_32; rw [List.mem_singleton.mp hx]; exact pr_155) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_242 : Nat.Prime 1170959703645757020356429592821621225422694193411228630449187887 :=
  prime_of_morr_sq (F := 15317219145562376081550047688356004494367709873) (d := 5) (invD := 468383881458302808142571837128648490169077677364491452179675155) rfl (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    rfl [⟨15317219145562376081550047688356004494367709873, 1, 585479851822878510178214796410810612711347096705614315224593942, 585479851822878510178214796410810612711347096705614315224593943, [(2, 585479851822878510178214796410810612711347096705614315224593947, 585479851822878510178214796410810612711347096705614315224593945), (55472, 595324543026577753429171904500399377680336277873892543219721973, 1094863459615649735845785159770826801753194093056426900700043434), (42153, 244746627143209449305389753048835749043493681321297244206789177, 245657138836095061205269886874528057489456779292867290942456730), (44133, 529300164436675855551090520530403552662752784075008456645473216, 272786732310475934639120297908731607431727390451596292604756046), (9403, 130459984810131795592521234573490625200624677004736675853720777, 246367729298794020170573364499083675612286102245614747940323765), (14396, 50911573253108465075673979711419901300928033675912570162309474, 377802830654518206625264815620635177125614879100413344431924213), (28257, 320391063320963479164551418348221549594613780391039073079662661, 516826714791220684984038036896706657088788529160992227628331591), (8479, 40752114855451633639151693135273023147735707936962528447257496, 824215807042383227467237835246495898815883298197243462723669460), (20596, 975353164451555436977278845308597643430327937791304125019935732, 830981423213412587903964439317770477886073961963940930612197731), (32175, 113834823294636231891459969781675989655203577282008163144192082, 1053754376651156269694922455026535399793071689132593925312703580), (11684, 677563222091432104981763214404399929832873430313367881605740296, 645232277833938952834204713288009289086091254921297768864668041), (50475, 626583911115664257240751323622867291359002543444884400069127362, 750662109023508016296700262609843086144351212014358869223099382), (64904, 1028457128350535327105088279807577338997342806994204943066337371, 669446611072659554688164831361029881015268546339489183823715135), (60464, 1, 0)], 224006508105053975128717968554718146059458436437628987063241980, 822036858436725074731493171772705657303601562679151161606011591, [(271, 892488723519387433842481701777776483608279471492785675552100500, 532315645156701324944169499530473180353766197493871104639070684), (39012, 650551087593820323756903805690544017846287852977595400389395634, 549391771567858741138233512652378276809839208752675328640897156), (55219, 493733193215312220668821544098552993631391473894089879160910611, 344199538080114014372409853044262507882465062876536427755321007), (23344, 224006508105053975128717968554718146059458436437628987063241980, 822036858436725074731493171772705657303601562679151161606011591)], true, 429788658411344628171357950014008934743987869024674674166867757⟩] rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_232) rfl
private lemma pr_243 : Nat.Prime 38597010273382026865943479201909913542774057395694590257401367491 :=
  prime_of_pock_cube (F := 3763996343172907823181) (fuel := 27) (t := 2924455078192091296602) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 37109903770097122787121452437928497212720622236179518763770444261), (31, 1, 2, 3315941810816001440094925347164880712676380195919127355520680382), (2957, 1, 2, 17429447271928518162708176320576228831326265305845786344911097444), (13687209658048181, 1, 2, 17245680888639967139310411866573605167071044619594727645598683510)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_10; rcases List.mem_cons.mp hx with rfl | hx; exact pr_65; rw [List.mem_singleton.mp hx]; exact pr_196) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_244 : Nat.Prime 75669095503491566933730319033438128979068336589618885586371454791 :=
  prime_of_pock_cube (F := 6186998089140681385330) (fuel := 27) (t := 1311811630906985149119) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 37834547751745783466865159516719064489534168294809442793185727395), (5, 1, 2, 44987882157490071474619420931841511110385517134581246651514219595), (19, 1, 2, 62336686451448352883336089785544762240092852728706370848152223060), (17807, 1, 2, 20003391958787459531516400240605762346640275442688290600519609620), (29583121, 1, 2, 4162705195181975132798129106434691452885467762697933459524500322), (61814681, 1, 2, 24840363496574383026545170302077144817690960873003258188182681148)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rcases List.mem_cons.mp hx with rfl | hx; exact pr_77; rcases List.mem_cons.mp hx with rfl | hx; exact pr_137; rw [List.mem_singleton.mp hx]; exact pr_142) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_245 : Nat.Prime 220850092209355591999793321040563526382178219220559368038951319096656329 :=
  prime_of_morr_sq (F := 75669095503491566933730319033438128979068336589618885586371454791) (d := 11) (invD := 20077281109941417454526665549142138762016201747323578912631938099696030) rfl (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    rfl [⟨75669095503491566933730319033438128979068336589618885586371454791, 1, 176680073767484473599834656832450821105742575376447494431161055277325062, 176680073767484473599834656832450821105742575376447494431161055277325063, [(8191, 2062869144818841011941218300748315470284926572224246801307717118483249, 58706985674835445254498425902202064903543120088849062828713475751293106), (51459, 47389752180208250536466371135941795107384556646005859354327242650474466, 6058616742176204717699100877144518722465193983409261999199459224120335), (8598, 50682157852770810473097598348468177800790876878402992542779177804229131, 104997510769255604024291600555116054901930467051979684503179837382901760), (3995, 12420403050359397723452779252661011798502074635696988137533506368346113, 201118641258355401707503948989036131417473264603469913302771443408676695), (61860, 173026702208265721526590238514035091983462636274906184165760349604152211, 99366661371418624958298607239084068684317935257790905323770304403251081), (65239, 75435794610118784048329089303193305733369935313587118404672427807800027, 162962040098926009875702921736590967848103759411836319880264997135728080), (894, 27527841797761586416876636763398530690915488798446400461636009404537917, 150049517508204741870009285477930003822211414843663705663240961716487159), (21985, 127724707538519710032036178638376426179283786026571817201994610467731427, 66975420248099615318545459605285408957144192956532006479642807042604404), (11583, 56036987002435512660534358933569266357723420548927345197131470761394153, 129054800583706888815165057785925968450948920371630249995398501158821023), (5860, 76973818501401001559188973768387879837818917456362025813464780755051872, 118406455145258039471578287200432239645521662414163227498321653762798298), (2517, 101646244125538713661413531130714081665168407932486224150773752827414067, 91348363487573148934496436070252559906629210685575005905261796926103657), (28673, 94181564260458239195714730721835782300758897946088277747677614322614845, 71917995513490569508215103814386035603378553219465704818839416223891638), (56275, 16674861447617763566548625550775865271888251233704240736087007074587618, 182249206176735316964578450699985181621323175723363999645207541850380527), (50538, 218983291496593294290329230341079481635784417966412502513454750823085543, 68434439098746104873336579108462434528362087113271458309883283850413437), (458, 1, 0)], 130983397701918594738290411213613185490550677120834435070594780449346085, 79004008167695590535196053758235116397083954977175127770483938673345454, [(44, 67238427133115979278247135696759732206278783347439905307207534594023268, 7742928187141265151856246695649152002487977922623159339877764332616788), (35046, 130983397701918594738290411213613185490550677120834435070594780449346085, 79004008167695590535196053758235116397083954977175127770483938673345454)], true, 205230255959216211403784909981558138870486829772168168553560927714083673⟩] rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_244) rfl
private lemma pr_246 : Nat.Prime 716171738279936333516135703472238582357740879066811460526078609533491401 :=
  prime_of_pock_cube (F := 999302118486855404505675) (fuel := 30) (t := 770659473076609291932176) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(3, 1, 2, 487041323079763281930409032348242397455915444543418730830119790616408359), (5, 2, 2, 299239404847305947561442096219690318660577286876501638257385707924739488), (77787881659, 1, 2, 297212516663296135645670973370064327891238272875697940671780540089563850), (171286683251, 1, 2, 4856463653956901998850881336333425408064530090307164696168027284338711)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_168; rw [List.mem_singleton.mp hx]; exact pr_171) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_247 : Nat.Prime 533814655216614399228598624256166690718030500662938433620811978014960510157392051 :=
  prime_of_pock_sq (F := 1170959703645757020356429592821621225422694193411228630449187887) (fuel := 34) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(1170959703645757020356429592821621225422694193411228630449187887, 1, 2, 77826321755850989576155049027508697103255517340557701963603447874402371571660756)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_242) rfl
private lemma pr_248 : Nat.Prime 92897955647359008899356456805468205761821887949033838480828064114299133061291669987 :=
  prime_of_pock_cube (F := 5846647742276538048838483818) (fuel := 35) (t := 5335200840197843670024686739) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 2, 46448977823679504449678228402734102880910943974516919240414032057149566530645834993), (3, 1, 2, 38699348150473010876691768190354390371447373914267493054800893196756694501212922799), (151, 1, 2, 6300577697150014690986410299188208209832955113196144208916475584319331145742758073), (504608960771, 1, 2, 62514917575052853571008900981982296843800938238625073804863874061086429365397586551), (12788622637243, 1, 2, 66654609479909095949649483579749628833140946012327022000180943998096520344348898728)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_29; rcases List.mem_cons.mp hx with rfl | hx; exact pr_175; rw [List.mem_singleton.mp hx]; exact pr_185) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_249 : Nat.Prime 130851280453037064756317028872918995935731868404502382444554756621930025436662224870381199 :=
  prime_of_morr_sq (F := 716171738279936333516135703472238582357740879066811460526078609533491401) (d := 3) (invD := 87234186968691376504211352581945997290487912269668254963036504414620016957774816580254133) rfl (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    rfl [⟨716171738279936333516135703472238582357740879066811460526078609533491401, 1, 130851280453037064756317028872918995935731868404502382444554756621930025436662224870381197, 130851280453037064756317028872918995935731868404502382444554756621930025436662224870381198, [(263, 74678382703987799392422536322746538188140962511368075269426831262063699491794207617245922, 41600271240380667136668179398519094134384845527413115029056321642536255769416583871437017), (7283, 122366385395988873135483657001615771618384071059444180275770020908192623970632750388071500, 115305807448573941861034452417307570028131001349232682713085223453334469474261933945203636), (16106, 8544796462837697545925337622821694722225770099150771385903235890359096345770480107379905, 40664075369884995948488764579286817460116422332211674924850333311363195517982724628768227), (23793, 85284665991574792714895203289614108098092587973400646124582575765388125054433999981162760, 115059315282254252118649340260384723077572454347690604682997146776808330760607591657482427), (2978, 22650814273062954859765033409779861580079931314518879726360376668201509450963013939667738, 40730281945260917104239717982862318325947128885945112766992537238521507813457517416181250), (51142, 77806011879678470362574462324795771769527474649109486280602799529690056434838653406231440, 24749804078120095616789211868605044418743850492492974149849877052035035708132541405244672), (33646, 60697419418987516196150661670393617430959545876671479392994810693242980563836258939439843, 48492549979744394934181730384430581898976247342900312906410558757019270747258700321055145), (62017, 115348065458741186951682315949593065143494621086950255446763077843630608414369702993304509, 96723081157141430699881333293107267560805706270049256676053390254339229811166563194209560), (6323, 69105767002839662313377088286521754283360182743515862279604367307982506471447513486994619, 93034506482551683165785182067470725790850493325911545488461661829556270935964305869067968), (18085, 99333957855049471034325255027540891696169763158037155840129280395934552881161623304543651, 80282912107530313325513425201361158355781794551671541996088174335357372441742594924353070), (61112, 9349803494511869275442817575058843706315598652198830529916894872906079724726770899868726, 86819342005895573429340615099926709819257589394199320306551258212252151717973836855345400), (32120, 115334018786837547360909055639984693576100981420974085696636298510566350645853382666649844, 75976050023664723133866137687194654087498083138996620893571768955813832677554721021624537), (25129, 68487124657466353552440397538652461020515275776848721672519877718858957473766185534240029, 86204055589821518733892769310813252924640726656289662638868533486037615672802241439897875), (53615, 126530632766085234922774784075362200625585478227658696910352057953056377043881673754261778, 93582943629154184463162750840808069790655328180316023629717272411209868437126389248986470), (23000, 47700387979910363456749579626891865096191391189875942625805015974454861537694427658107697, 10552701994990716487545806093085015346783934711856966853952355217711510919925051409181507), (46325, 78266995324637617118324893623267126082162832868592536025950583091356725300670120080952304, 23760357332769546414582916232972939677217805925695156229270601633944148595185520726730099), (20940, 8710045083694003473463067064415724039305379796681582397042075810799586703486188663058918, 17110137106675154937637102702723289225604416660262008202504504479492197020879251046384098), (10047, 109952160129640497762643467396328199241380736444321132535895358047375628507631733130387389, 80353735292733497743469153591234205503981296381936328725647799849387434911226684565105873), (5776, 1, 0)], 682266282821144833900059178944001622300597957771614104434100323476549180301148851103677, 94631686757054998702914834352292605616358109554407261636471391686557250271359376453279424, [(649, 99004421801781625117737911150051118968688541711314257233514095790701647202885577148550857, 12171801870003485292570400065144914290259942717904482367908001755362980612167576378293866), (7474, 107748410716012827702090780197593069594444413430539404544185944675835642896651306080349227, 123489850932955158785945179846054676876373548014261043975820361891403704242933076668098929), (3508, 102553302090307146279167257440503666479558951161318138209105482145061774602084969656738795, 19249446713985383704659823161812986991698533326918546515105473155199459164949176092185623), (14864, 682266282821144833900059178944001622300597957771614104434100323476549180301148851103677, 94631686757054998702914834352292605616358109554407261636471391686557250271359376453279424)], true, 2914804528217046314111446848975508118433168713324623990943321664691292958199324239165693⟩] rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_246) rfl
private lemma pr_250 : Nat.Prime 3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263312437614928321 :=
  prime_of_morr_sq (F := 533814655216614399228598624256166690718030500662938433620811978014960510157392051) (d := 3) (invD := 1008732867932987072940783876553490825706347735119259117795266099846992004219611266278421104145871642774) rfl (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    rfl [⟨533814655216614399228598624256166690718030500662938433620811978014960510157392051, 1, 3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263312437614928319, 3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263312437614928320, [(21, 3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263311924908807095, 3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263312141603911216), (40512, 2983985890137904192691856072130727412022212854319157829153179823133392472666169083051365033010978157320, 268503944199552170259784786102165315693351342641330244853240443480201436447062701730202514977702548278), (16043, 2018051903408341307413678003572971752634879350246146816639236460640304676910327838828903943330698793981, 1804511887885292590965756653441783884714215275744908601415221580882259344929981169357002424662672172189), (17442, 1696459952899985731796466086029750512174520588604732784040029095552525599500221491161722585771113724088, 2279099576517621759900607332092047038639453901929936348022815458287931025142415894110787850596679246003), (36630, 430217994031338359311172649771230855829053602582546833243821078659195901940239062810068842621756615467, 481517645309849991376898863973415635596016712897771218611030854833720423094633668156563656228880538951), (26753, 392628545049862315803801325169552767616370280430753628851312163304563333584143680741523629635667742309, 1005723238525386725863867375844424541202067736194373671160587602950326743819681244136366974246752762518), (13809, 1696629912964738739258871317245413049127745322805436884991257381573457046375812786533624422647072705113, 2420133910771932541637074502404486595706476922365105151414213042973015543241278454249700841169872761867), (4623, 1579055722174456989269303492653635131917327920974100750736096380484354793791109777837755794239868773539, 1999981256015839634399496892073299954190365633426141947261448586986212726390306182191083312873588093147), (39305, 1532784592345979483216468536260058463494537642347509215349070886552804214272896624574788249851651569571, 1674599682886002244974433456304050498311443900526565208043505536856475898712751093712195118483621529658), (49249, 2152537396003863712054266535015411064315948136284974218036897166006257233310992891118598724976987342923, 1732812844459764331514818290725138298214658681805159931750409164713278251229349755860794553373678151845), (16997, 2384995639740334441210602620911596513567263647767604077431213328391375571706577281367973721242794225784, 872769897271103687398729864779549376060257839318527360544864750695131861487106920905681172101127035429), (45614, 2540231472261729868760014205410067897606895418532323023849283793976058828288629347266008335976817210338, 1099883547536665929660603198956579119319563562881765203184137232802930974818046543294329500028637645510), (39423, 2769585666470927984056470285798040591148371205246309320152842841272448510123793984375846826782559549081, 1195127466273558934759627126553756323341234575166613395014043348554668079375034160334210672793058232285), (8391, 17109320132008020016241882349499872427814788164190140025761813179345807378235358013759992456150750852, 2663555545795980425051017384036919180875492925210969976097834073331276732416178663331865072993066627103), (2428, 768386121332033262860701606919955138745177714800154824120064499744901983330836803499627546262244736810, 1399299232033866762795615538691626059268289831791987304495900806372369675991085502694505336719664162758), (41051, 860723128356077862735831069043555638389802373099442508727333801179736989146178829293838564996927834363, 917136933800321281761707071498117423830951851892420125714240726295058639942849414291140608364680910088), (49898, 1009535599298657718410489250657087894395610603267450772802453580779166776190309803010138006989866808589, 2790417105212623268992640952955661481113581677203287710362048304364020571690763819896835058064168009326), (28777, 39659328242733007490678520083404731410762374104791281176651848263779981078694313770909158775094374699, 2518526021768447999125681092737624263519979015274405971710506378676735226264983606581938224237362127253), (23791, 3015976535629945542112893756379358403737759835806825415204638274805444378361478751953926912758439224889, 2242971412024257422558705587514583680614815098943875710069377720207712597445079790094312783717591353067), (42027, 2599508031805791548264915233376865160087299061221214509942975213485116868596301230810198906827348589327, 1106357296945767126885355034490615200446687335318610716520833629316541353173812611439361364362772230166), (30694, 381558978769136052831853468193792457713446397577975244135490221738719618233435243670667213961968202765, 1401518395242999538901218314682416849964445909952339136631833776079184312768818037702631133005864428693), (57794, 1, 0)], 919159395143311472972594727044075899379014273041606146695036983801793074345712447832975254062021456744, 2203658028021070597853742428609518093588583797649071301176428901864109288756727438076882731114647418991, [(307, 2361433950876578689051778536271614319063532930578081437159980198704478248071209576995606164559748703132, 1961715428231721762700742677231827688368532262321195795575382640675625345271266933686916842863882381596), (20803, 2552546090152845940026779614355052630514841795101876847829651152622430351107185846464061148769902404970, 2432369928785486241799637390044101920633043458490146916608352321248268331552099399334854683191349463974), (63130, 2256964779367077924374548483486240299473282082606326448225135701601317372756716999727118267928652537336, 2807744075592595741496927015819443024445963236548840754427681031424755170860417495812308373036794525757), (11462, 635123754662679690944197798769087289275609409038899598158891284031256377294112490673936032394357717454, 2792881101517041125553445583101540445358887970277744923654688019674873796210363342613245448765688344184), (50230, 919159395143311472972594727044075899379014273041606146695036983801793074345712447832975254062021456744, 2203658028021070597853742428609518093588583797649071301176428901864109288756727438076882731114647418991)], true, 2076272024882661816968725769843142468140625191696247510374102142856877358552815701947836157080340522843⟩] rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_247) rfl
private lemma pr_251 : Nat.Prime 2699369154588673407189537653657141449590186539179137399220132083190550603291679748561054874694352516062331 :=
  prime_of_morr_sq (F := 3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263312437614928321) (d := 2) (invD := 1349684577294336703594768826828570724795093269589568699610066041595275301645839874280527437347176258031166) rfl (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    rfl [⟨3026198603798961218822351629660472477119043205357777353385798299540976012658833798835263312437614928321, 1, 2699369154588673407189537653657141449590186539179137399220132083190550603291679748561054874694352516062328, 2699369154588673407189537653657141449590186539179137399220132083190550603291679748561054874694352516062329, [(19283, 1893706671332478419263128352730102521323952881547320157474796173051802818514229384387360127051755110078162, 1771227705268919128468117886737484394862071128747798278239098502075917759830893919235190541451915656494421), (26586, 2209277018642558443464348954243661642261323594547094158523870002695647955649617308913802664997100248719386, 791270030898438040733200662803390260781325037841573604011340868444631955523452213598502209957219250731865), (23745, 1624899236446187711424378462727576341652782179978825390322319781055581532013704503384276456060968879717956, 1101782448253919440527511265289935503974092940456253800052410675226893538294958413786237836265813967757251), (26730, 1428818782590345236192113445596035660964202296485615995888488470756475169917819776371223207628975506794788, 167013284757227817326244568563637378836084516673768026939168599247093594142502646613135111346836883008386), (37396, 1858810993702251008589934331711317426605869721207193862880258073882436596641369929202657001615815872307304, 2665480980669824741665153403098959596424502965862939589049187671946437237548498567156254076037613477758451), (8759, 2278166641925359377113167792617690408705332195345909206871127822486028258780671891710381872563135584073448, 463892173949143358196737232276497849177114933512905529195771650571269235669956233900440831916526122363500), (62458, 800571072296592162056712551570587811275057156642777317433540650204429053293878443069755598168743681784788, 189064492456835399863616582188605837953425737458834708159188820669611273658788413997839281136439298751270), (61018, 2082519289761853380124720595658038827954819136354269636773754678113836552556679687240891100679260654232589, 2200147331587592455909515983689019499611223437176796618408124725774569266369294326458926607148286621297479), (64506, 2204732814103205876175907619239311701700485159109754587922947204733485359857923785374795583651590336199334, 1381488899779446638173197031345177971543056976334504833782692565739587566139573776542678669621766244586284), (21219, 1158003583603060815379512132724223665036944555252664952389733555250807872515071002834468551728163698029629, 1366672639595120306392650688473084866173158803193116645009811787338804825981503937867614858666403329990047), (23128, 2545345963398613512224312684362231697967160036265406859187509034480665688604804600625851773912764519078968, 2191476360283116097270979639169576179223741041294647535167188955003088638259937744810453136956520800946935), (55904, 1707320065938688677549733838238060968950652524412929338806624466823575656693455691464394772723634178296789, 2019439088029743967489578971039056091377638643258252749909345064697534258814174323413670607246759411776298), (38134, 339519445890740129321189660128267331099390319061166448142730711986326320011503921566276622688071783830045, 1531417463014981492474588036154967725806798084939905830537755206857729737878110547740547901843761837903545), (13701, 2646701678049878300755514622710291748839055387151130612509961329828030587855216852775929160086390579325855, 511512695623703559253169985909491054587718479751992428724182567576025738118023359222602592588295613786048), (3646, 868048833241528693667438405603954014909312242786052951279320410590336204853857101537869173404438319053210, 1313779419257448287067185029215754375115591301834296417551018412689466872848675121251210609431391996771928), (49083, 1028288825576669213933921011936104528316226741263908670408808419180668518472606114125655263507360041307350, 1189257458154880406820584538016309622007351785510788341824686200297280552479714615472419472930043137338001), (10463, 1616294804062146716976353014079475800253427219403125455016441422202581444868452075145196990694583488086756, 2501395507568558788600215595248016865564502149913981833744739012038845784099359994866538474368734036073927), (44831, 1125704876676037648397830070651244760612786942087119745332078381447912604560707381763605750252015724668422, 505741926388441876023301338629966431089153508562548134056932457029283577121390745485896879321762115154588), (54016, 2353224115090640949272648954144681136340293005808842308493501673865021089132890949579137951247702656845043, 601073350925036405430469373894577865041869413735830313990939996505958656621072861321276541638619533205665), (1909, 88561748739467357969997965165702866652356812918468811598324898805060656067859668061672307650937022073987, 1645720638151613351772529597339910873505177291660283253171648502963523295072180532337276228377051180251641), (51322, 2080674785382296833588423267684890548058837025683354905423281416522081810854133912593649739076466470306862, 869109255458190592844226296261999622540472395045529772169341552455504062717589549881843193137300247882402), (40060, 1, 0)], 624582798914358363101957997159106444890514664445701427493739872547724093987554585441258744477183908194307, 63170619445107261100677840692313708456713062604011417399528221204460715717418319982076477911467289962774, [(892, 624582798914358363101957997159106444890514664445701427493739872547724093987554585441258744477183908194307, 63170619445107261100677840692313708456713062604011417399528221204460715717418319982076477911467289962774)], true, 2339658455952482523011814829930045652498675958574310619605277968477336337643449469631749221982524870391923⟩] rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_250) rfl
private lemma pr_252 : Nat.Prime 27485854029485722668610360255339620836420929206066841720026923609117463381530413042814811499084686101787601 :=
  prime_of_comb (F1 := 65205838255085172661911825) (F2 := 3700133102027384657814824698) (M := 241270280573084206763869711710900005070389183908253850) (r0 := 37426771020042789838516141398624178054806361975939351) (fuel := 45) (d := 13) (invD := 16914371710452752411452529387901305130105187203733441058478106836379977465557177257116807076359806831869293)
    rfl (lt_of_nblt rfl) (lt_of_nblt rfl)
    (fun _ hx1 hx2 => bezout_lcm_dvd (g := 1) (a1 := 65205838255085172661911825) (a2 := 3700133102027384657814824698) (u := 286989417064383865678534619) (v := 5057489823749290976460862) rfl rfl rfl (Or.inr rfl) hx1 hx2)
    (lt_of_nblt rfl) rfl
    [(3, 1, 2, 24877652667285311161307000963019935332824548510256826758127597265335150736677352936275150372018175251421516), (5, 2, 2, 19747100445737549060692829550814498796735879312240047506007853823259370323462954671062426802139985753723010), (7, 2, 3, 18509104828018277914260681113694116759889335750918819824204212795819036292481795759794801971821900130878630), (29, 1, 2, 5346845029877945626030388051788609906066807257689268087006211709306544625736344266863117885075124389392878), (43, 1, 2, 6641719289281641979812515277148628963304696826341578270401807046580589357004116642604469597353287839277422), (79, 1, 2, 9098763641618225430688612196584022127607203749613072465791051402791305535248834339636593650083780022596934), (709, 1, 2, 2281801889932242631932204732426319945750116340900093700626053801672843811837156256403754443350716352396115), (254032544894327, 1, 2, 23040300625741911285416452984397338714815926918277394472094377551639307832391735643911440636090101053031457)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_9; rcases List.mem_cons.mp hx with rfl | hx; exact pr_13; rcases List.mem_cons.mp hx with rfl | hx; exact pr_20; rcases List.mem_cons.mp hx with rfl | hx; exact pr_45; rw [List.mem_singleton.mp hx]; exact pr_192) rfl
    [⟨2, 1, 2390074263433541101618292196116488768384428626614507975654515096444996815785253308070853173833450965372837, 9560297053734164406473168784465955073537714506458031902618060385779987263141013232283412695333803861491340, [(2, 26914314531708136753005986034529156130937696273615546334544322173011051099494808990884824870559295653546279, 14444361852924444048910548489573562556758068656496374287651199930689328582354356948776025702732594964644526), (65277, 16749950212490967488779790015795710149719693598665763076564606529680743086148514843031770851319540212001420, 4074761212699305820174766760823182486770962439587631578753592584559968380408342116618916643370891494674602), (59225, 2762021035673389338150395514556608333079075606215576326322650166901596192759339781136335676168038632420591, 18377821717492882019919093431067573524193942458206523008897206904923636453090427293663807194859273836150152), (54818, 23840885990414685711107571636000282479775345687766853076988361337924592272001273510573852086067193090512227, 8520578922886821336364972488693192179357950060222944840314713359006147429629065134435980967802024306756076), (11076, 26994537480977394207777579272468570028262060276129669833522132153420808724334682141655415705819618790619457, 14809734210693446997715029669520847638308232296137992960042559663491410029142073089427246204298943661627685), (36350, 18945924286084541035022123563258895188122435921311150435404684916880201317903674352604649790966069482506002, 20924671689976703985470855332914375041352381296457762481313178856791459408254048756200173258397457392031996), (53981, 3851732913312090954226483653460731446288818641658101191924402108214466781758336974565732611442987284922051, 13271672757334955053506787168721741757067111188811349645113195822853408477890383394554745041653044715483197), (41181, 11711495306009494392526383930672594509302201202598689955699531160746648354382311485376218275219439576931239, 15203566643006175683436326740506919255307060252705729943086358710289854064214107716355134011913599939867423), (62270, 26087027248366436717904519515480420112551990565939606545931425670232860595555878242500635737718702992615552, 24791310770823621386546366889015665014446738336502225977475256969828966042475628536702098770741172430846437), (54964, 7757002610430933716755198707709301632073845854704149853569681399804175421683747873384651186555981274724003, 5748532441701644159893802687259014480846041030734748342142227659845273596840250552659416430788520068913094), (48067, 3298862039112559324347958353514332769117059181410640425304956435638575559154931077315556802709587158302131, 10860609746178177583676821026492940351018978982789274721398840298082653500253229133498674215814777549442134), (21280, 27366210452920338254112221870518978535119258215439233081449097868345202097709367186593213958930854668677879, 770587156014209038035929215821163648199749465257230101837077492436489643580585127399227912724245148825150), (64483, 17870217433278196526987980609985580979677615236075736980438755613495218755284126463740561125126875710308318, 21732086658041678056594826974890675312786876372686673077218524061619803863858569826097532701394735545311706), (32178, 8133523261431372178914591150634604722047618875276179508255804614331754000092170806891817055035981089170605, 22712356079614908465779393927365395717789298586202288136945520813817899671746891075371995585504039105937787), (22517, 25677722845532371458229831490862388879519720931483779107171575184745475512808858422632426109962802780466941, 12408942517803898278433581319446156946429117786960005832415465294356202375787855318013619343620121629453464), (50310, 23468937371244752502950322769572335970630777613081338376711473454802461273479670058276781217831070488904945, 15596743292670300839548725513465460502028847149022018289690292646491310271854467567411588935548903977335459), (63652, 20237345707492152289527925678791559809353928822793127253312161043124157069947330314376266256418964280351500, 13197465792237506202627489879659839932402999172588093219317978402890720743539211489311674389283791527459998), (62994, 14026018445176438401472691514198986624450643411690460104096463035149081511813264538577815182426853851519630, 15006978691657312506588313259447694991165081120679491358877988561888104374419056962161683713493547008255462), (8103, 8429902481888225257900229081989389329353966565104528715986869681477183437455121103740135837991689530572705, 5731098769471398365184630329767765113889011450724628177105198947806360397248484154117855044725260012425399), (64985, 11713813702133715151743814568325176456388027129412917834929684480963121943013016554092222763113188741480449, 6372519693687624316515412864144004234583684797884943797045530932828718793829499059896666948789868488784293), (31159, 20067763647438349611298549274450198101228968581487035425730084846044917008080143601292682046330501449336061, 3838436478804758414208099559583839058785305274637161360707541760422140894272248239696352010080472342799526), (4219, 6426070719741616193096977154561802834275203363864218693837242117205374080868272342032688523040593296616856, 24981703280178521481437878140001021480073512474569775758231045049313418462795745762010100038483731550279058), (13266, 1, 0)], 27485854029485722668610360255339620836420929206066841720026923609117463381530413042814811499084686101787600, 0, [(1, 2390074263433541101618292196116488768384428626614507975654515096444996815785253308070853173833450965372837, 9560297053734164406473168784465955073537714506458031902618060385779987263141013232283412695333803861491340), (32638, 26474523081867063372913626454885646738589902669779382068202191061530659810669916484130401522441957132174618, 12201171260692019554717629335904042943585890902892222448823416175606539501913745372460126409585157166089483), (62380, 9470028267144498035571569106079758083768519307992716131450959489501940876344369116017552000903583236526048, 12892762143857242698327025870660375388900879496617301058214033446782090785397448538599020270289815944282388), (60177, 382890746860991424123666348593149030786022597880863028226854093152774697440070156795690762940446897601981, 21727599813909848988034812715105177065754177236910015607577150301373215923537646345417145777234409141790593), (5538, 1257611236068451468488901551916575712657311099523176937351415776905199334320562923567023850801837195528848, 16754293568423844659250888150314132132592977347944436989844772114053404877917062567449842027409242491673221), (18175, 2898910202477094941785254282338692159226991887817180099900552978794738664700311699508847238730175042190861, 676582290637426600330722612628233380107061179028915884341332773229010027041326656353932685735510996391601), (26990, 23518769064763554530519743461178728240350100000293187201621447998210144484148283640527308164171659901886698, 26358762944244524571225361904306236500473206287466973343571940584647287571662880671225781034859524970769736), (53358, 16106373921627730444175290995934768013451574239713463988366636086247352141955170067742922902689667379854477, 8892516555128192785815225036398960562712961394066088207958880641069142837869866980624129097545491833110317), (63903, 9350318765966429768361426377717677815521458551808420112147981876785603554370834855888715940246608542662730, 24863191679601839379444919871433389247496324774739436483948839257376486627106085256273988762819207348206457), (27482, 25126811074896587701485691377100951863575897081170925486612331815567272229270540672691321861907343397335720, 26333421682655456138974682218427584331797839531947523694749742295886373063946755575613591896801894189907659), (24033, 3691026238957504182057377763882387870820937348043174679852046031494376105457671246522634439224921688257443, 7637750649522767249495401385809554948638875044149018103224022511133936641408884107170534747420318077105199), (43408, 1702615513109739900177719966352383876910657707603932273938274032185468115659824233186638743503728441231247, 22272771541745151164071945326959891480334476654347310706514571185953436717839821036949324968819537807580766), (32241, 6515523330602851983785162517841235994015950576821446847797303396857754940318556182171050312959925779955247, 23987008572435558608190210006722894586813370654622537680446588875720556037347115935042183875268783758191349), (48857, 7305739710784996430175965756144934292968742761745202740809305757707075586980490448651019788418506407783270, 11350166890692598139628772835083999273711361201707121423290090735984476046589345963859222773791961495778543), (11258, 15625774742131380486611344850745195940461169547486979497561590634422079719238957517819196476613532408709138, 19197032796472238425998698436986766180191266333466077031144171520677655847580306778612631075869298344791705), (57923, 13459374105021641652293839086980218364260554133047093270863876380826031698677369950538886517030847377616432, 10299594305834451210908400957328110331576665186157072901876814056991379314728593680103631708717530407756856), (31826, 14396630133103651865519913327380924121811087791621775369841762257776497523935299181001186276000487374046342, 212006456132405852460840167851141714041030032159104891297256991379049983992598093113379527610150783835117), (31497, 5341311193268101434490101556246211459138750358512971007374957243834695450823560864445026456029897615362889, 9038229119425978076454522525264783309647869575521893727985963199915894881713601342957078902610406613126545), (4051, 19205991832865427616174530804940191833794376671396975883717636429063045925716425205807575676182501555523431, 4700362607304065653680422710389556755687274872626828498205761649577846314555275786615906088443605950062492), (65260, 24858761325757846576301709353513141976973058574957560759875035043912187017905451709965631756723015416930389, 2449334863354633205423786966495019267624659416554132037620157531637244454651999737007162571678592488380034), (48347, 5527247449150649497135014149569278693116386210192557746582677878951731049976842870548547836674557618589822, 23240964006252589128278923223025558307611905696484111475035360320616646190613377311733553706147446098965342), (34877, 14256921491789566270901042394544482220991310400251016338987928139334016090848424693178472266719252881789153, 2029954196278014955927844508309104742909049142067018145411943512897412381632225529204837238344135365825), (39401, 27485854029485722668610360255339620836420929206066841720026923609117463381530413042814811499084686101787600, 0)], false, 13742927014742861334305180127669810418210464603033420860013461804558731690765206521407405749542343050893800⟩, ⟨107, 1, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964599, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964600, [(2, 16796910795796830519706331267151990511146123403707514384460897761127338733157474637275718138329530395536869, 25958862138958738075909784685598530789953099805729794957803205630833159860334278984880655304691092429466068), (65277, 24944253959027386629650350794130649244435930264416462705912674712158177527549720419333660658337725167659228, 1602983418512147662401031164359765067449432997819212725234738292955777430348903546852508927465712602214382), (59225, 15673536527088635028700977425702001988303872861166624712089502331802586939369814294320573953930041521461816, 21420153619239744631487133024738889228250372472143157908704289720862061203825643035471191457083629581539050), (54818, 15162577716546063885015017642489333619492800778554245219364418896470292284756088212756264530425260075155719, 21404792962073775976461448519687067177108984647939249110427024396583253044864974838107367242352835693885601), (11076, 18488766065766164270641347865538269801158518922948072142092891027634607922816033529338816870034218020098409, 15788595190903463175993652867807155184936642150714147456539391937908025195764564889814273095826936927094527), (36350, 10195511320760616151190169871138566439201689838896072150591047616913637596718167321148712631032116328445598, 2675624880971379448543672089626229031050365629238640258086502760402505238217727302342185019278408706943966), (53981, 13539027671496245930359728636117965963557305177671771551463392087888467740460645427753895068071694607266835, 5609477757942667353752883753020420550673379603071469549092286963809194051859391057587614817506475375164115), (41181, 11505217342673034675388696364428104038878880397903748547595133023466062861636636571770516511268667862168446, 2972469358870228085498179027508469143670917863110056719841017118343625639427882612402794993475650598856137), (62270, 2798274858777647190943914824084206244303731384172677480699446349069309805046689597616880842941999090301658, 9397162129355745876296872772670654347346793875402545963085208218119159094732906808083985414152635289479916), (54964, 7383470233891849334337352580110132722297996111322636961543616679131681140883495125627111467767113010014887, 1854198693752604875682097674639253920921182195917487770658096956261625719539422163221507301697013803747545), (48067, 19843071394570757661290880562980453788354503786911892952576333828671730083617098654658940973738546252886960, 2033584148367752775663336598965020482969320134380292438172969169568539684213608695783842855857209727009515), (21280, 17785961594706209358416653071574883408043330769276970458909819729680959742236074543017924962996001527038437, 21358169114733567845745400448026866338716695825764285339452121670292592227040699660721448358553829567100690), (64483, 6014389619564869702868226433099851975331290248196372633893749470024124047326423242852922565248206679524620, 9957435284404940291170593219502816911817332405940275417800617139190888269934054128492832513886022556042330), (32178, 4895369617525470807454940607243524144616642881310469845180873001919655776430114999653754363385575779874193, 4301662417789939781114017693345614974646768073209727693977189534937058996212157391829682606032678017071501), (22517, 18998123117109065907084078899499919596287533709706991360629624777442927878236098931982436438087441767512594, 13066774598576037407610099855762282669370284170535653372791466266393991625784068543078404922349996925628348), (50310, 14947891082880565358747650157636185377162693602867252495930568970345903869330712293742177545559689338207128, 8440902403320691383450110958028252891972890356503377544395706282477586850469377760052164888962135725323953), (63652, 11856159509092961954950081314904451718422701782611321070774225652314922470316538441713811109839904688819940, 25794363423461603395051740212840360368955401487082728024542926849739395115060313982134754229843166136323948), (62994, 4461939778029853266516749591419143231387591386801136249909255853412002196886739117049785855841673865693788, 12108552507884230539128230428277180733025405687666180998007042399832079638229273176569731399938814764570313), (8103, 3754496007180618763889852228045521888804213980157074232135795266612916348654862558868338502043969878538245, 11756809455592267495737329933329632246044780135504572569890043377073345752903298754678929024521957543351694), (64985, 241814694867007551176329771173769848745146537581009742387382006954028878216692148732485222975683161279555, 1038469629668350305089874196071004906595572910848745233553135671579687991370034434459992149061826724359009), (31159, 6307704598946483322448422516329362846892533916418668772191042234318945945917495827565730417606136430134779, 26180772797724998372904646116246783825804634137314842196255876233809162121493680119871813308675233676276976), (4219, 5621184729899958932326446210895094271052855996676314384000741530557589874234883419940695047941889926826336, 3885883232866005427247127978070228664554114522259155532167575069040174538823163063030699732447057852739158), (13266, 1, 0)], 3330503117937015172841071316610926393837781519919683991655238223226011759773393842131779627476399876020347, 20276668997934696953728288517316077840540168967013525281964249036979754756656426422074649074731970148477495, [(1835, 24085060526212153484826085988534369427430745313638543759149061625294992970239630681065221793706439657309678, 4233918001266404202763787640665803634849333780092289537354116098864375376555264839557391234614241317297929), (3003, 15838084366498151997381487410819052025432043004765257818753325869535408684077387318826669573253571615708208, 1330170320588545588167718685615529838866066592184229944531122739826898830489252735528953920196166336769165), (29911, 23823864864953541048272271165510424677854529070475622990660945004404976116297825182915990871388101046771109, 8503468329317082032704249597029899818789157942368250829917550865697649851202246288930899554400024169121058), (42365, 12184689614172246106137080071315467208008638320372319606459587957317647332195605585546143629687040415973545, 12820559813899635013824194127064363947213614106606597318132197888587662206620035807203036522705090877259942), (3402, 2530663854843636679952289256836626442781415722155072581820742443099063483020445819924446758605821537276753, 7640475303103081536344822889791070229614071888059340932053752231696134097982945703416421972040447768430606), (10304, 20656495577518269268397233214773745384762246551438901900402081084639973719826364825879448409939844915697941, 23821905249840342071061499954162041966694323851506423697372815408873317947109137901649060140368811480500323), (18146, 19039573317498116817292741675740997326233459110635299271819967849742424466795263609974520483861359077173450, 4209888956235170962383272713303253431084349828580508608800319331588930968675235000981898438274676082869702), (63668, 16135430655598041276482391811408451987016283140557534132937963885412041543329203567103515524667117543026384, 22395862573276113230406678281796712307576831074582620200341920711839211755116050265235804009472295410318765), (1738, 13032137948848893255260733093324782076275560289115148655443228122857767228238639607761989701233566168318514, 20667533655000159952670057489698350292041549030981731475260241449721622842383241369955941346741832908637564), (43323, 19995122789498789555241947701104771981170581231424222306834199106496036296908366015956418419113222488143714, 4031705212589657789515944809820471133751078586738948077096219814834645956827465373277503637369060666294718), (16123, 4525744155785498077285555064241679970214828485524025135938302949352779077180183073056319803514394623368551, 7723205487430104283404810053935055915555901408854393534792819304304837728715120122873500448969308093585203), (34289, 19764284399375895400072369533182169422101263603241725578382333864296097832774812627531061489576761313339164, 13270870337821121949438707207165508364342374233932421406203357043024493349404696934936837372370929886747140), (24800, 12012998605823845685685079379714447253533443126394743299179043403709697385289616331216546255592145767067120, 13062342633753303392379019277309061526211472243104762108742465534473130447502420333169285681320430616417767), (11235, 18384844982214877665285515251501592312129939160496694711168157038122215244729235939962338469724094798264228, 16238287886460170246045438707552823680794390837304168779378143778910673799755022478456509278558671608666992), (12719, 10494331523998764378375766478192232527581552277375065931205217042083445639155780873165468834634061310900183, 20047918973502551099844137958285566674248708419143718216718973667421308869855688104154405586275338907220634), (60006, 24981939786584465570331381518990743821308147363566208773381781750649393276174044873713706715839274567998158, 27459782765024152378568386647647357492347194234793691710951019832357942714192834147094212132877544664929663), (1813, 1731046064255330266244870787616244526834373641709314798549373344860199525744616437572136154108294483930260, 2393226485172752555526793051962886326514528525525844255867820810225766335436203570733138204214262831544727), (46012, 16111632317581374524304544015271741784378646718068622376147986624265475877646997680725632280950370677823774, 23354835573724799707565651134398142764494647297717375359818612091501342550521485139051393614651516123390042), (12244, 24904267611593566113894771359909537017257841556008617917929921181945293253625508159034601157878167070089982, 5423390116306334413960870767724233421286962669542352910123326928322841548761220967777503788571860401794661), (37652, 13732593739860471739986006740006055760864115292976203952712348206426369294924929819524300601349270430691014, 25723741865124242902983746300746493689146807601662560135404485667493384317892960318627925456177467541127890), (55775, 12192921956743486493321452633912665086552556943025280446159317943232326810789428720915552562243017275979452, 9290356426521197133779581409511718854726706908046001541057065278159799707815734808529318308429872854103015), (42998, 3330503117937015172841071316610926393837781519919683991655238223226011759773393842131779627476399876020347, 20276668997934696953728288517316077840540168967013525281964249036979754756656426422074649074731970148477495)], true, 14760081208719315475308919416973684304090240177850445046073366396443700765901112129204856968512259403160233⟩, ⟨3866333, 1, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964599, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964600, [(2, 16796910795796830519706331267151990511146123403707514384460897761127338733157474637275718138329530395536869, 25958862138958738075909784685598530789953099805729794957803205630833159860334278984880655304691092429466068), (65277, 24944253959027386629650350794130649244435930264416462705912674712158177527549720419333660658337725167659228, 1602983418512147662401031164359765067449432997819212725234738292955777430348903546852508927465712602214382), (59225, 15673536527088635028700977425702001988303872861166624712089502331802586939369814294320573953930041521461816, 21420153619239744631487133024738889228250372472143157908704289720862061203825643035471191457083629581539050), (54818, 15162577716546063885015017642489333619492800778554245219364418896470292284756088212756264530425260075155719, 21404792962073775976461448519687067177108984647939249110427024396583253044864974838107367242352835693885601), (11076, 18488766065766164270641347865538269801158518922948072142092891027634607922816033529338816870034218020098409, 15788595190903463175993652867807155184936642150714147456539391937908025195764564889814273095826936927094527), (36350, 10195511320760616151190169871138566439201689838896072150591047616913637596718167321148712631032116328445598, 2675624880971379448543672089626229031050365629238640258086502760402505238217727302342185019278408706943966), (53981, 13539027671496245930359728636117965963557305177671771551463392087888467740460645427753895068071694607266835, 5609477757942667353752883753020420550673379603071469549092286963809194051859391057587614817506475375164115), (41181, 11505217342673034675388696364428104038878880397903748547595133023466062861636636571770516511268667862168446, 2972469358870228085498179027508469143670917863110056719841017118343625639427882612402794993475650598856137), (62270, 2798274858777647190943914824084206244303731384172677480699446349069309805046689597616880842941999090301658, 9397162129355745876296872772670654347346793875402545963085208218119159094732906808083985414152635289479916), (54964, 7383470233891849334337352580110132722297996111322636961543616679131681140883495125627111467767113010014887, 1854198693752604875682097674639253920921182195917487770658096956261625719539422163221507301697013803747545), (48067, 19843071394570757661290880562980453788354503786911892952576333828671730083617098654658940973738546252886960, 2033584148367752775663336598965020482969320134380292438172969169568539684213608695783842855857209727009515), (21280, 17785961594706209358416653071574883408043330769276970458909819729680959742236074543017924962996001527038437, 21358169114733567845745400448026866338716695825764285339452121670292592227040699660721448358553829567100690), (64483, 6014389619564869702868226433099851975331290248196372633893749470024124047326423242852922565248206679524620, 9957435284404940291170593219502816911817332405940275417800617139190888269934054128492832513886022556042330), (32178, 4895369617525470807454940607243524144616642881310469845180873001919655776430114999653754363385575779874193, 4301662417789939781114017693345614974646768073209727693977189534937058996212157391829682606032678017071501), (22517, 18998123117109065907084078899499919596287533709706991360629624777442927878236098931982436438087441767512594, 13066774598576037407610099855762282669370284170535653372791466266393991625784068543078404922349996925628348), (50310, 14947891082880565358747650157636185377162693602867252495930568970345903869330712293742177545559689338207128, 8440902403320691383450110958028252891972890356503377544395706282477586850469377760052164888962135725323953), (63652, 11856159509092961954950081314904451718422701782611321070774225652314922470316538441713811109839904688819940, 25794363423461603395051740212840360368955401487082728024542926849739395115060313982134754229843166136323948), (62994, 4461939778029853266516749591419143231387591386801136249909255853412002196886739117049785855841673865693788, 12108552507884230539128230428277180733025405687666180998007042399832079638229273176569731399938814764570313), (8103, 3754496007180618763889852228045521888804213980157074232135795266612916348654862558868338502043969878538245, 11756809455592267495737329933329632246044780135504572569890043377073345752903298754678929024521957543351694), (64985, 241814694867007551176329771173769848745146537581009742387382006954028878216692148732485222975683161279555, 1038469629668350305089874196071004906595572910848745233553135671579687991370034434459992149061826724359009), (31159, 6307704598946483322448422516329362846892533916418668772191042234318945945917495827565730417606136430134779, 26180772797724998372904646116246783825804634137314842196255876233809162121493680119871813308675233676276976), (4219, 5621184729899958932326446210895094271052855996676314384000741530557589874234883419940695047941889926826336, 3885883232866005427247127978070228664554114522259155532167575069040174538823163063030699732447057852739158), (13266, 1, 0)], 20385927956989694492903830119802496409835592708865656342915913001657045522676576937974901146975518614068305, 18214693133180098545886547429660461043525091903093473232355606184241931244882414996787388591495495744032639, [(3328, 10854795537873317455390656753518185866633281973105638087428537662011037929811384349723639382752839912577054, 20648462603088015270151217846656463500775193730826416456554125588065328554434751853151181740538329871299677), (14086, 22095224474955153853708928293847561383153201477461219039469308168933951080826894501355781255214389766942467, 11588218869804045437278304171112723444249555572374946314121704505757137635527750573884839566886787056165245), (60411, 14336221477832052829264835561116165334068222596177014814897071080258029504944553130697316185055977934319878, 24154958904014987001438804251753681610257478389948613466663790578821562444869843807443000887440947329829464), (43781, 2529935120741543937099344856721586183302693477663216684686911562843650768170474187846054607400630248358619, 25273783014340633136569766939172804928824755836647426407067318885382173712247715923335348211594562718654723), (54383, 25538420522364880141142559710243474220362798918927765756049252284857221822412757490042648557297782707890388, 23391565147682098037090655556351017520580881711764377949244314278509428050233689945441987826346464579510174), (11442, 22810423424844809843117680574152819528623074002270487354828272824363892928407962524077262103706760221909815, 20803430993426210997096079666537546505852269715482229209781568519779837144393606057488607752545904686715018), (61580, 3061309509598373342709117064801263776238588510129127150618619611202764023779837195947415163548117769238060, 6903481416682944244778277689974672532584934995355213307570094951749127601406719912258097352342125638102038), (1537, 14692297319564397811541421766822299062444360592378963852847445492909981967123434049234445329333841247082570, 17468143389368239005298141418034566797091967004150599268856549629870314774600403660821707605254682080275013), (51836, 3513675643356437775245198007927039798953749192086137379256641121920572623315014139440724368052516367294861, 5407439743203626193362904929532848211254963872869524779517982323050492898462229704091176186781282811326116), (46546, 11916890881630769928776796691457878822958358697849062714276893676770691742963849248070505678921185391706105, 6169238147863523475998787124638956829872430214647166591809491059452140904146579167759465470770251841006307), (35551, 16301602094274692984013350176751906355094747339177537900189723842023860543535196282872368177978380142016916, 9890802263489121816464824454037938670392261645834374455885715475558873724824212363322887245388846054315138), (17597, 20214688873114898921082230577038676049417050920312043508484227662225161663286654810336820537021643501503703, 8873594903728917021879234071231223869050633764239491013035160066035695937753555191602057853036776183576342), (35133, 18760666553992565943079169916617647839704059266861784466551595670764393343665325531516990519812865240581304, 14601618553886611517292854691953770175771277679449268181981006298228970951289512445726711352074716905896902), (24822, 18693755506905659024628273774340427108334615033780733531801787317006141342322247542567270819017906180552203, 26780559767635451393584266784801244020885124232277190024343769186916544987512934398944323623789511032021745), (9981, 11572612206974444957686992022616505079149413918910675879880291687091170349754577623231595404364190315511415, 11704821943413409250484695308900714623496784741701536754537219380358099242543070728918230182448301487341786), (6987, 11474056725944221230866355461363693553246473698165868937951506716409849723175760843928026756622435368945174, 1687862953937560344825138891668130067446872488573892755154907486917487963827857183670554048866487166243889), (19979, 13453255829863029720332305680575102883459957441511568203494662421207661957430836212344207141962997745545770, 16670101227745948640231081669709887362038832862177607944263633853825153547900930745370118846926096424759962), (38698, 13123213277308639148416409484436129145413482571362864906813731004004667496480683796019552423565390695812434, 19739395818747532013474469117879854153629097674659712377040818871629804614804296643131974847653664444097051), (43126, 16821493888336718785429311321204859091840564742036631130171213673173845382985876000026376345041819453938541, 8913154120034908323952254792863237458758275095351117077574963765932244275041167541698279964349452669917940), (41066, 22049695763259092412162561236629164494045346893810860556668663950506213893318231676171906214133225127219875, 9883794717099513372908498044617756553593122280835094498638139555399450231282014245464662084154106260397274), (37114, 20385927956989694492903830119802496409835592708865656342915913001657045522676576937974901146975518614068305, 18214693133180098545886547429660461043525091903093473232355606184241931244882414996787388591495495744032639)], true, 16487336718028945845398081322300135925634076312435041698448047160106722253052667166575567276461927852587979⟩, ⟨7275479, 1, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964599, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964600, [(2, 16796910795796830519706331267151990511146123403707514384460897761127338733157474637275718138329530395536869, 25958862138958738075909784685598530789953099805729794957803205630833159860334278984880655304691092429466068), (65277, 24944253959027386629650350794130649244435930264416462705912674712158177527549720419333660658337725167659228, 1602983418512147662401031164359765067449432997819212725234738292955777430348903546852508927465712602214382), (59225, 15673536527088635028700977425702001988303872861166624712089502331802586939369814294320573953930041521461816, 21420153619239744631487133024738889228250372472143157908704289720862061203825643035471191457083629581539050), (54818, 15162577716546063885015017642489333619492800778554245219364418896470292284756088212756264530425260075155719, 21404792962073775976461448519687067177108984647939249110427024396583253044864974838107367242352835693885601), (11076, 18488766065766164270641347865538269801158518922948072142092891027634607922816033529338816870034218020098409, 15788595190903463175993652867807155184936642150714147456539391937908025195764564889814273095826936927094527), (36350, 10195511320760616151190169871138566439201689838896072150591047616913637596718167321148712631032116328445598, 2675624880971379448543672089626229031050365629238640258086502760402505238217727302342185019278408706943966), (53981, 13539027671496245930359728636117965963557305177671771551463392087888467740460645427753895068071694607266835, 5609477757942667353752883753020420550673379603071469549092286963809194051859391057587614817506475375164115), (41181, 11505217342673034675388696364428104038878880397903748547595133023466062861636636571770516511268667862168446, 2972469358870228085498179027508469143670917863110056719841017118343625639427882612402794993475650598856137), (62270, 2798274858777647190943914824084206244303731384172677480699446349069309805046689597616880842941999090301658, 9397162129355745876296872772670654347346793875402545963085208218119159094732906808083985414152635289479916), (54964, 7383470233891849334337352580110132722297996111322636961543616679131681140883495125627111467767113010014887, 1854198693752604875682097674639253920921182195917487770658096956261625719539422163221507301697013803747545), (48067, 19843071394570757661290880562980453788354503786911892952576333828671730083617098654658940973738546252886960, 2033584148367752775663336598965020482969320134380292438172969169568539684213608695783842855857209727009515), (21280, 17785961594706209358416653071574883408043330769276970458909819729680959742236074543017924962996001527038437, 21358169114733567845745400448026866338716695825764285339452121670292592227040699660721448358553829567100690), (64483, 6014389619564869702868226433099851975331290248196372633893749470024124047326423242852922565248206679524620, 9957435284404940291170593219502816911817332405940275417800617139190888269934054128492832513886022556042330), (32178, 4895369617525470807454940607243524144616642881310469845180873001919655776430114999653754363385575779874193, 4301662417789939781114017693345614974646768073209727693977189534937058996212157391829682606032678017071501), (22517, 18998123117109065907084078899499919596287533709706991360629624777442927878236098931982436438087441767512594, 13066774598576037407610099855762282669370284170535653372791466266393991625784068543078404922349996925628348), (50310, 14947891082880565358747650157636185377162693602867252495930568970345903869330712293742177545559689338207128, 8440902403320691383450110958028252891972890356503377544395706282477586850469377760052164888962135725323953), (63652, 11856159509092961954950081314904451718422701782611321070774225652314922470316538441713811109839904688819940, 25794363423461603395051740212840360368955401487082728024542926849739395115060313982134754229843166136323948), (62994, 4461939778029853266516749591419143231387591386801136249909255853412002196886739117049785855841673865693788, 12108552507884230539128230428277180733025405687666180998007042399832079638229273176569731399938814764570313), (8103, 3754496007180618763889852228045521888804213980157074232135795266612916348654862558868338502043969878538245, 11756809455592267495737329933329632246044780135504572569890043377073345752903298754678929024521957543351694), (64985, 241814694867007551176329771173769848745146537581009742387382006954028878216692148732485222975683161279555, 1038469629668350305089874196071004906595572910848745233553135671579687991370034434459992149061826724359009), (31159, 6307704598946483322448422516329362846892533916418668772191042234318945945917495827565730417606136430134779, 26180772797724998372904646116246783825804634137314842196255876233809162121493680119871813308675233676276976), (4219, 5621184729899958932326446210895094271052855996676314384000741530557589874234883419940695047941889926826336, 3885883232866005427247127978070228664554114522259155532167575069040174538823163063030699732447057852739158), (13266, 1, 0)], 13790402771579371004644153363264015554221413877672375449434362477928457041658975819915769750571754261166, 14630833287946416586910679536799377808617985887683798514233832831822899668119539908829997699185373525014840, [(1768, 89972488594186551111555325969247573866851177799980894762024386647846009490422331593856538878748247369243, 2533914837665455410691936154143722797918772834610076373494730409983085174707287677815104667834165279661330), (44502, 13313064009196399006694147376570128086477710496200726520729751720135558550721042132698521840311207474662047, 10309891494541270867855267504160314952722575670490159190932890039463173837790929106098035383928966269951181), (16726, 26856292097238285836773150215551096382890790113750008877148981925503973726438594911455081016084394947266533, 8888876454889686114431899134168030141813720222787262140958580651998546819633209544636302321454190821827793), (20832, 8069384459733917912566106107326265691390775332536733977041619736922024751692384783040267818379650672293759, 19752464231884439946354738218142015359936486905409473781126561468747664862144101072753347978385462462269364), (29568, 10540223334408086479678311200388030553160810156159634564407071776391424229592879037253753123105358060014643, 7375107676595452632763242160498493077436403635862077475580018849264023495205306782159956868144754746274853), (20851, 23359854896156753734794638512693079458474223414158949182653157869683304608452544950333401688130638767469495, 10583220285650669179986758069971226304278638712439395129572746216204274191523891148176373200426961579042455), (42430, 1145730640972413214123101790628703037017059855883194024551410803728039169232850018356981200266052508408947, 21093504676200082799535614435079358502057024071380561887159194280578216390207762003041740871124909039172972), (62886, 14210983835919615018975215593491753151248438532087864081398767735640203124361130691798107065271500012668229, 21911635134254707387725998438609168475497039904317490015864974534676277760332045132333318126007608967705663), (2117, 18819678509643086638265706008730080874904805635344962330582961922027926621866762170375102117079505687537725, 7664940548665137196395899672781798250019888690210709600204602331109757454781441245417024137527775185324359), (37769, 4082139909100135578791167645137752300238857840637280278407160168991711193870649040811622144563578071655144, 27238086775431802860359884114829551544554637403787103624347102230316597432367049900038651825092077478011290), (29996, 16356014153016568779379117901345074714904931262499482765503900320913141648616206574016643814513373825962597, 6996790740198380693222652259757737065651674105084129254961811272209227411908809240120557368230008665638032), (35456, 1759835371046122470323594195533444760054018550435125970278568671359519341078274645129368192752664173611583, 8958530765803932775741144016788752922291311466152000147705417831774079437097257709266653647394639099688871), (54117, 13217825446161945280576100833909952979703647253857217896136383914336546446769982638521887196338245362509819, 20458468423508061228310446274401045431729754102175619239838010163876400201693848714235373431979884377150062), (35196, 4878762503838156315021939383150848580066267007791195847432000250216185864436013982541873042799646415800235, 11266850608337175668487959718885692728184998253114129075206392949666361237084931315588197217723744094230143), (46547, 18069907415467690707349513253728960359327844990370972329567899346340854944872621654262551779324123269518475, 5983791546056188583245554182252147902561687948660230167286770044269320037393710925290077930749160587587536), (25853, 8057355026627559480920199084706616770161655823013234593812920377079728708565701090962978626771512257809801, 24115216773414964029093053882895516412042418358718430985024377343882914177670660217626917792593155033796891), (33756, 10677859126988622245000244087854908388853261686606145144134288789685301440501207543520088959209179432140004, 19232088029207637699806764728628706032301534298493096190821042088470345605668812832119138038487973473839662), (33533, 22488082930552791958405947429265852913745408528089560018402856552743656947261623872464426258759437588509801, 6824842344253194305368378057878481193708451265840492909981733935414320020757092135186251769407515857699495), (34249, 21667388317873741971799929666289530174639935775876128859156128819781977369411958464412212933910906593646074, 6741373551322275130870446103102103048754103735506461496485221756738752334907286521079645686133901068592319), (31737, 8184964866119044951283166260265304769670912117096570333869011942880833873357547354037420067709389036003782, 14874531045307154483010793824505674525893669429872834783753895427026387927528953153091002439275126613090174), (12414, 13790402771579371004644153363264015554221413877672375449434362477928457041658975819915769750571754261166, 14630833287946416586910679536799377808617985887683798514233832831822899668119539908829997699185373525014840)], true, 22077769212905865698934888828649584269815117315892292486035981813507172367552008067294322541148345338931705⟩, ⟨614671002901, 1, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964599, 4580975671580953778101726709223270139403488201011140286671153934852910563588402173802468583180781016964600, [(2, 16796910795796830519706331267151990511146123403707514384460897761127338733157474637275718138329530395536869, 25958862138958738075909784685598530789953099805729794957803205630833159860334278984880655304691092429466068), (65277, 24944253959027386629650350794130649244435930264416462705912674712158177527549720419333660658337725167659228, 1602983418512147662401031164359765067449432997819212725234738292955777430348903546852508927465712602214382), (59225, 15673536527088635028700977425702001988303872861166624712089502331802586939369814294320573953930041521461816, 21420153619239744631487133024738889228250372472143157908704289720862061203825643035471191457083629581539050), (54818, 15162577716546063885015017642489333619492800778554245219364418896470292284756088212756264530425260075155719, 21404792962073775976461448519687067177108984647939249110427024396583253044864974838107367242352835693885601), (11076, 18488766065766164270641347865538269801158518922948072142092891027634607922816033529338816870034218020098409, 15788595190903463175993652867807155184936642150714147456539391937908025195764564889814273095826936927094527), (36350, 10195511320760616151190169871138566439201689838896072150591047616913637596718167321148712631032116328445598, 2675624880971379448543672089626229031050365629238640258086502760402505238217727302342185019278408706943966), (53981, 13539027671496245930359728636117965963557305177671771551463392087888467740460645427753895068071694607266835, 5609477757942667353752883753020420550673379603071469549092286963809194051859391057587614817506475375164115), (41181, 11505217342673034675388696364428104038878880397903748547595133023466062861636636571770516511268667862168446, 2972469358870228085498179027508469143670917863110056719841017118343625639427882612402794993475650598856137), (62270, 2798274858777647190943914824084206244303731384172677480699446349069309805046689597616880842941999090301658, 9397162129355745876296872772670654347346793875402545963085208218119159094732906808083985414152635289479916), (54964, 7383470233891849334337352580110132722297996111322636961543616679131681140883495125627111467767113010014887, 1854198693752604875682097674639253920921182195917487770658096956261625719539422163221507301697013803747545), (48067, 19843071394570757661290880562980453788354503786911892952576333828671730083617098654658940973738546252886960, 2033584148367752775663336598965020482969320134380292438172969169568539684213608695783842855857209727009515), (21280, 17785961594706209358416653071574883408043330769276970458909819729680959742236074543017924962996001527038437, 21358169114733567845745400448026866338716695825764285339452121670292592227040699660721448358553829567100690), (64483, 6014389619564869702868226433099851975331290248196372633893749470024124047326423242852922565248206679524620, 9957435284404940291170593219502816911817332405940275417800617139190888269934054128492832513886022556042330), (32178, 4895369617525470807454940607243524144616642881310469845180873001919655776430114999653754363385575779874193, 4301662417789939781114017693345614974646768073209727693977189534937058996212157391829682606032678017071501), (22517, 18998123117109065907084078899499919596287533709706991360629624777442927878236098931982436438087441767512594, 13066774598576037407610099855762282669370284170535653372791466266393991625784068543078404922349996925628348), (50310, 14947891082880565358747650157636185377162693602867252495930568970345903869330712293742177545559689338207128, 8440902403320691383450110958028252891972890356503377544395706282477586850469377760052164888962135725323953), (63652, 11856159509092961954950081314904451718422701782611321070774225652314922470316538441713811109839904688819940, 25794363423461603395051740212840360368955401487082728024542926849739395115060313982134754229843166136323948), (62994, 4461939778029853266516749591419143231387591386801136249909255853412002196886739117049785855841673865693788, 12108552507884230539128230428277180733025405687666180998007042399832079638229273176569731399938814764570313), (8103, 3754496007180618763889852228045521888804213980157074232135795266612916348654862558868338502043969878538245, 11756809455592267495737329933329632246044780135504572569890043377073345752903298754678929024521957543351694), (64985, 241814694867007551176329771173769848745146537581009742387382006954028878216692148732485222975683161279555, 1038469629668350305089874196071004906595572910848745233553135671579687991370034434459992149061826724359009), (31159, 6307704598946483322448422516329362846892533916418668772191042234318945945917495827565730417606136430134779, 26180772797724998372904646116246783825804634137314842196255876233809162121493680119871813308675233676276976), (4219, 5621184729899958932326446210895094271052855996676314384000741530557589874234883419940695047941889926826336, 3885883232866005427247127978070228664554114522259155532167575069040174538823163063030699732447057852739158), (13266, 1, 0)], 25026040421651707702151746523141542529221411761836651549010869642841133342348805552311601000047804734899233, 4090872026876924953233483768985733930704585330223505639133347674823412633711300189991484113268436752660965, [(1371, 23844929832672785072735685004257868714513404556229846136441328769919729988238872700885098728730015173266595, 6582504712520023278711638994829968285894117412475425803190833535888950168576604134863011962347425308424782), (64235, 27441817350353196207130484361580538545763984242899537086914341433347210828454348836776058897534467774333573, 24606201595108766723432194545577274308680369579842591511722465266446910560434939772594315837645573978054964), (9093, 9758013023496533213776572697174927365253617218750715752635419943603130011406370576925526604096214651290061, 3134453720138445690907198534817932089162720756036653626994933264915903744528116601438117665882229755988556), (35006, 9371647209777528804773442927032428297962922566781798347299621294468717333649250442719357866194463189377285, 18024156531604896617519467499996914527320582325787025806520261643867266279662101541453501843260906098447418), (29304, 10744660685395554939493788711035993943933833343277160625658091709819240396599415976346631446265249694829619, 13392228365257488102711949024984349804170740923945757946384515621857338276258927592353657125622622849270520), (16194, 7907612292994702603242696648683458522704619494731241929987629630850530505815034398628402769374645580937964, 9572487547828884071045390679430588189035532023263271625666981450763993571709387884807197482298596683216602), (58183, 20680065139423912469795788665219750582193574159462112990876169553428644430007304471300017614500605070662602, 1303329291130529372354169360251288040867736417461421926100193130688476920454410488118742726195408407717133), (1844, 6942429240592150766289982022123560661990089039765654861473606699136933891540925297742253405622266334290074, 26606256730333881359817352145610702474422231074466026484544197922092553998974648328036086501183150905002909), (54514, 12790253064364517404860092198197980143883391569135113041046641507454215635542340794932954372308659594930819, 11120392918845731870446981371616154298030579285040095859600138521051475454046715187376194537674081390038308), (36193, 11924768121673483332597756165975255650944596635888515340386409011896152501283376011122976265088366160676619, 26754722862485902175162172691100489141503604436538657640706364417411785002842673771347856778630190297206334), (12565, 1849165194992980617758254876862424599995978300296795151994967263880111565709933774747577545855607653175367, 2395073264483157791039938242018518629199632186283887663936227580808652903192756728424404443442631521712980), (20077, 13016957753028041109440027179733155010608400614093059503265650631008490564039963081059212064034762152076114, 5606946418719883187863089445732681046478636087965073621234291468211213149267809563050515075096030515205064), (32087, 7246303538225491474308618126204111926503867499016456720129782345388635877472153219594463182930562130593054, 5057270999290552462658642092794024670951773260032685739898444388059436099770434992400404968371096715580636), (49439, 26007126243134888203036220269872493405210497359902942046376368804639871465685521403774457568308871569055402, 17562824595687912627122038286169605757787017456706979315842312863986037993966205373209063237346799096582911), (18327, 22768059040220169871631644303740337860421929972220826977357877110063214661729536424186844870145259095175785, 2795672890104395116745229781029863585889335117211994078636317373224357808192711422484934239888303248448640), (26517, 21357746211069498436504084595572751618459731189875784077378409879275500999401752613318706096289090030912746, 5948093808428061921576609514715060979350333305134445621333515107401868113616896042684553400002343684659482), (31644, 19556787208035948015739934819283596497915681158834480938293605393553685433924311622436982134904912574618927, 20690951151059516364096791839544231872721137259221180719768732746146123020026514670373300106156737539976722), (60107, 5502769179542830846438653498118464200212153580482029346470061973308224083312288656261614519168078958946192, 353349161797340801601849879000901493899033737393544708772404992343431104792213508943583688977724167601173), (6635, 18041387867154193840515236734540486135563028991584829570017986175926163853234585196449901056097499600942014, 21216276536033620941447344679156504938769461538811958984634104456882879031988539158164592134755838456977067), (60682, 25026040421651707702151746523141542529221411761836651549010869642841133342348805552311601000047804734899233, 4090872026876924953233483768985733930704585330223505639133347674823412633711300189991484113268436752660965)], true, 15918591829850827827596813974578744695790485240907103966408795892019441538488887093162530667148511990325989⟩] rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_24; rcases List.mem_cons.mp hx with rfl | hx; exact pr_126; rcases List.mem_cons.mp hx with rfl | hx; exact pr_127; rw [List.mem_singleton.mp hx]; exact pr_177) rfl
    (Or.inr ⟨lt_of_nblt rfl, rfl, rfl, (Or.inr (ne_of_nbeq_false rfl))⟩)
private lemma pr_253 : Nat.Prime 85196635564480502844708159712425968978086789589623569005096732777758827146665869628746732762306236810203811071 :=
  prime_of_pock_sq (F := 92897955647359008899356456805468205761821887949033838480828064114299133061291669987) (fuel := 46) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(92897955647359008899356456805468205761821887949033838480828064114299133061291669987, 1, 2, 28477121202100744415332032655395399434415050187095074197661961976901080799731939554770902468014535516182700862)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_248) rfl
private lemma pr_254 : Nat.Prime 91588019915633166327821690138276466521280222166861730175848250090666510342315068733846348990364669227925344611954091714991 :=
  prime_of_pock_cube (F := 75738652092977108430533112107472216189294) (fuel := 51) (t := 53467055874671907920116670801949126464916) (lt_of_nblt rfl) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2, 1, 3, 45794009957816583163910845069138233260640111083430865087924125045333255171157534366923174495182334613962672305977045857495), (3, 3, 2, 7256471678536901578489453493613131033149849932859209370212777138495130144909317454845693366354767666181014443254133280008), (7, 2, 2, 38017515637364290790232798848940079302981874883795606111015825519835950003122327770359752840890803840021304540748540434751), (13, 1, 2, 68879084891582500755841438593939701485460313539132976973269264817455681979735409239499638388525761044885915352015416319907), (19, 1, 2, 83651673292065039773799543865206460490023864895316557754225219948730459493335455400796884885793982493786584693795687554021), (23, 1, 2, 39958004589213574883243765895484327150640651650965711886634596678754310617107710638006333947636627774304563916023859943644), (37, 1, 2, 1444319859530263078696313900082058445158292495879658553224307041990109647529544174199704952690766984256622856550445090357), (47, 1, 2, 82692473230102043508716877892352973190764086131453459851897938834375005414628016425572596783657645689654626782364494956510), (6163, 1, 2, 3640443585159231506595885085113952757772692200871784020760137871119258283439793219774598961552962166203717575736257462218), (626752201, 1, 2, 28806955329714505230338994682804684368658876237013152146713794308268472738571372534721040801378678448850597666526173481570), (750093367182454717, 1, 2, 87303223869392071114909852525736270639476711961628493116468926882225894110789276738608542334874303761950526252961545171874)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_1; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_7; rcases List.mem_cons.mp hx with rfl | hx; exact pr_8; rcases List.mem_cons.mp hx with rfl | hx; exact pr_11; rcases List.mem_cons.mp hx with rfl | hx; exact pr_14; rcases List.mem_cons.mp hx with rfl | hx; exact pr_72; rcases List.mem_cons.mp hx with rfl | hx; exact pr_153; rw [List.mem_singleton.mp hx]; exact pr_200) rfl (Or.inr ⟨lt_of_nblt rfl, lt_of_nblt rfl⟩)
private lemma pr_255 : Nat.Prime 325640236535626135170596830706916552990832952057258439674097668980234722188276523381350265174399270081117403386994435202018804983227001 :=
  prime_of_pock_sq (F := 2699369154588673407189537653657141449590186539179137399220132083190550603291679748561054874694352516062331) (fuel := 56) (lt_of_nblt rfl) (lt_of_nblt rfl)
    [(2699369154588673407189537653657141449590186539179137399220132083190550603291679748561054874694352516062331, 1, 2, 113868081133906762913354691874145194538527541995523489096454148950396861560531777663770792075031240201459901281903884705568028919582096)] rfl rfl (by intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact pr_251) rfl
private lemma pr_256 : Nat.Prime 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240551 :=
  prime_of_comb (F1 := 305333210434775436693017568539188525) (F2 := 1483681942037726847231347347620712) (M := 453017370626481543631323968684418995187791927753358926794689962729800) (r0 := 127114936089684298321566458224309648961214128730851149899688819702751) (fuel := 57) (d := 3) (invD := 116557813040804842858508146860253116770785800887851296727131187642285234051267647089728160748539579051385118435126626697030363523299493701)
    rfl (lt_of_nblt rfl) (lt_of_nblt rfl)
    (fun _ hx1 hx2 => bezout_lcm_dvd (g := 1) (a1 := 305333210434775436693017568539188525) (a2 := 1483681942037726847231347347620712) (u := 208157730219848280190095774937355) (v := 42837663682521263150404315544209398) rfl rfl rfl (Or.inr rfl) hx1 hx2)
    (lt_of_nblt rfl) rfl
    [(5, 2, 2, 54407560901998947926155102775454613526074961056883970681900651211297578737823002623119212929446114292335717164362596845707620897736748258), (7, 2, 2, 150202804943891664340366079535033158598846008018370063224093501273673228117987861990802336503464057106099942769766069857660748140851044893), (13, 1, 2, 39880315573071209412560951320133790302237432218906166929422547553214536379987706384291780034596632976747476169308783934075988193954382539), (17, 1, 2, 77319418322817742623022476852339219569647171718393138970020451260028412132033376884351456298476891104171603745853244176372579625351333753), (31, 2, 2, 29896715257280491354931272855841030380414216456237102730429596046158717453930320385601753426228930916078927076331496499223965844478267822), (97, 1, 2, 152610717425144240185558433970841152961240783402891526689493446319466741914230967746242087148436005801027203146804599537636390697407656926), (696438947153, 1, 2, 123465312980658296113286723056212589941405237337919954792355355604196004588295921144508358428046005975226124923944075825325923390632594044), (17372707576729, 1, 2, 13246771196347455676386754880326314439361102030681961435319921652664296076141918853854782478469978828017180976123967482040245853170462132)] rfl rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_2; rcases List.mem_cons.mp hx with rfl | hx; exact pr_3; rcases List.mem_cons.mp hx with rfl | hx; exact pr_5; rcases List.mem_cons.mp hx with rfl | hx; exact pr_6; rcases List.mem_cons.mp hx with rfl | hx; exact pr_10; rcases List.mem_cons.mp hx with rfl | hx; exact pr_22; rcases List.mem_cons.mp hx with rfl | hx; exact pr_178; rw [List.mem_singleton.mp hx]; exact pr_188) rfl
    [⟨2, 3, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, [(240, 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001, 53434381273784938611084314446717319203058084891050447935890083199268755699276437630011411199186853962760366520953399988621925247191591200), (35653, 64427713371389948283921248168361065476046273643843881295404941044586501617670486078798735834038884257381174802583694644263662676673676494, 49322202169702446659623811044644021063287147012239134482575900483898789835343933432947639075493344034864852053444614176142090598572793226), (57671, 116547757844989236083870286503188281268974420373241116265946535262200036675988443073873228993741571998580240457232339889914954536723626286, 112380500918019635613945118486698882502368002917296093914212148562181820565272765155093603184100338974661491483231185019416720444606491416), (62506, 12110552770888383101861654614629897645277591458274791174053424485685356654027544760438406624159810020657074119406159941931924644775543447, 151969682224566966547184947361152584272068944390352849917409507809972025431334235784839357857234483228156064351659536103833776491892035031), (2895, 155182649189949145756105089622533015960328480201067046406921898092203080554610255779488976040119022525811643952613871942669768364418055933, 143166146222566790724427884436501340573286945826584770517642307201501860440338397713868259132613989725220139353567493159842360864592400736), (835, 84584098439778243801082548346104784997188228026661461484320861560882421456511817499086074897258216179019942671338058050161717798218923459, 76073011665415438561400013867592698866248043439460767481965154282704229794113727703531959647178703971924377394080826961512190789700680439), (8980, 55423725891098974136033562644340481495563060265934216390593836718860059628932553934909822601640486999659938157511616940089086083930748324, 83535950563942214817879150873936761154567802260418224661862386699923979778727825828846874319470793247931612778551375133771074191149611545), (37007, 170253379569088683364570065914281692912058929149028727156809950100722650000708180441407544289208346479118256967881057864633848092309121771, 2852053236061940927113784628688821357937132420233850766409001653671004806000791252014652860502345339914158945692615124639045727922311895), (36276, 167926388388155975396767023974805220747264893547272049926376183020430320703876082008469889802423548170233225724619117262233047164617197669, 147931813283456704084835763493776817148419449720140501477638721834388279241906320898058363180578519244851974235861612973816041721803247722), (34547, 120681022273862091885661536471440274454451894762033853919044197063199548836526889115880125918632134526066492564683276441887599813209013860, 68665993002532071507170313832008732315539397426723974948530541598618197430146257499814341174230242209524065702405744178248463662394496059), (41448, 27558932843685494543694349815807484518578174394395218694745397442746299695083904350790993421444168395275308591180118920995696379143389322, 81767887419625751992385071990998954928643196708993769970111460114578823784134784136394483712552789530951607776828457024623372943351025798), (4287, 24132249005792451604736473541902023092502169852449576336265419676968337493876484504324342192395241217553600397813712637585415451385197971, 49588374251779850086713547059815425337837422618360302702835091143088394502400320440230927864050984700410297476721508031880335815052592881), (20144, 7304245909465837067130277922507319922604119135909818431544471167924732928534225870245746772763700840540478915376787951388832190596338986, 98494344403715159993181185437652760129881921173120079267622957221622248533556093886890712178918193142162470967714781177984468037035567479), (63148, 85054344621572327596525383404868735406395487533849452491134741759637043875722358959742479621482251712837375723845406376773548687735039359, 45120192406819752886193610881945534206193747201723539008803735922509100889626637600165634301905899469801565746199459333537911304379683908), (10469, 33018296790430777468071240058418653870644811955705532789421956854160176609426455130933057390778520306113290672003807153709602759169448880, 169140225738237619310625569818063794809504414786227875702220593710281845587863254537458408481782774702973916310976806137814939928323298131), (29325, 130011788765085687818195718310488682223758930430343261285502965603875177258040131920125975091825150501865496576207423054901225478491227657, 117365081004259287810550092417873039360256440809487349439724890903966420703365055680037648856220096508636639942864945439955229116505737095), (28179, 31936396466087515259305180090977771589238270891780673496498582467916680060094207702528992055554205800263428347578885831995946595772568212, 130148015304819861347449024686679942567462729979517450010337269292878823583781161808549439473123534890152814576507757777351406717892109285), (37681, 59536882960820567480749557590298020662454495209183902550866598689495937829429842803595668028583779655575872186886340908056594485542529090, 64519726305738357268496166581574493666660794649617318235138430601138987844444792034717951524128617182315497476565556872335750298766875696), (54811, 54168003743245572237346381886112028191730714726635879945977835858461418002506114890905674031344065854982079744550063000947678569252773084, 141291027086792052761747189973959291237534962483895608245979679073541572573565621442616260376764281592332687313265132823874378320552753322), (32175, 163044926584938983011216474180964086152175576168962348622251359311343461054306004979190995826150034094319319144271407376985234785580242672, 150297975692907271933805116102871836608025897301591227178686507416754705290539217207353643618916252371811349067105259390258891550539651791), (22968, 123411103574479498231072282474219978394703790402661146635736138911353645275580102505342826516892098054837178201155220275650238255367658785, 169896906563832035076948123590346260730571433242883961883635879977435815764199117388254734106752854691493082209256457680698821828164911597), (57323, 58462699260579758463878549629361012270622524238991842727639988984088087477076996335758188853578691943569831437511600239393743989141002554, 143515912385236078980000920858445211837635077563719749425487224098281354981834624683078181601892528301115790019599415134691239530893406796), (10178, 125152836165134120315911434776748837167990986936216281243424289815676640697229074667732079344230669306600629781941438068744999576033132319, 125691422459014664809721165503283344716777087722992243391805582018880261466173500144465913016497565271609817736840101109641895733702094964), (14888, 58248784340188607483387326634419696885272467483960787694173597839189679190099095771423336212283052809785097075006913886828938043889472605, 172398127162130941974216011893073206260338874252472461979082802341862343680457715668959180196237949406113750630826037392919983937042531683), (850, 167173141024848939883470823443399059582859433624951733321061269239426774522507944128037855926815875363037455870571982508376078063034384118, 94631243459553396543336134979180918835108465444021505712004983281239879662918027890644449499573153509833385844660707112311242607574413528), (26874, 100938495598347785281892461762932963731934272348778784834556875558845958618567236067299628200277237909972732551676211725215652274793442009, 103500557654688898702161991127054545299632406119771222383546180751244676511755811067274359839916224297631638522239094091146893686120385408), (44776, 85603922820808733568288398194761585209675259233110721872026215901047213321214638657943994816291301376641866869116761722682095635846659131, 30221257119564321047784706452232363720881116454146921975901590242999413329075912475669677466091078883555451452241153153337054809066738684), (10077, 160612154890034680313474474604991354165410251233797146288412719045217236777389824879364773753582423046764145061766869595851192455864280457, 94416785668144718195930146602749408269492302274047324781465245537196330209345270513584965065052156925330357438316206983084552911926399004), (60136, 1, 0)], 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, 0, [(120, 215117483293667343269395572129533809402226157909946070310691469040001, 124198136886993663861946583649325575017108660080943914216015371795600), (17826, 8864131251381733196484887379446274940680729144964138192636769878921282407592139852784056864066383528695576597834746618213280712467838398, 152403602943744475148609070943619591003556767015745983692243400244251982508847541194760149860452799061213041505350494761744439124214949628), (61603, 56576508864453244523363716561823961062306218011562975074469238299459482401609801907878914158955421926714655387050394203836146105692701568, 165832083786719782224000685523242762429365468812514617754536286705493201198810889429595160617033147806377728242861798605782028529612854134), (64021, 7833976656957043152258380188628886914530710416080346092054332260193981203505865080275290139175755349375614499975614499436316979846640282, 119220246256271896416217422851742287657373227099787404468617957185179070697246781868449716327431592603066108966371868414129520605887362602), (1447, 150436892183110843755740011719651342805771025984533069264966532774651189897377611672197083516126792345938277444534277308341332461118726969, 134724586635304889309290641246517469973242756740007590364100187511124005205385453300539381550131086033263848961437320144610094263507685873), (33185, 60257711058465152078927851083631273907598159093129898386270037133868767780973002323149378171101548687131791829846003080474766917351744526, 7036062751104038683478315250852049627317674790937759083495708398155446931688746008285651956346357905627864504273799487066944033160871983), (37258, 50160105969181123984773149421183103572786383185634620352622209946540518225454486640498738740139367847002724684529859885513513441687961858, 150331171665999893398009830605992546575186033484746959931481654115683862785743122304826350592174603353148217377041278373828939107107166040), (18503, 101508387873123378263979497936966837616989410343093665355839626291743591112467290641889907134488204528214459455074174688787135422769026888, 149531279526076756066852596154395395717848571119436780734194648765974022310055166582709031184459375416817768709663730024620918629757365808), (50906, 103988424215328829090449773875314060302961894505454805021608623681758403976637251543386651811862846211787271447943758272828591103037428803, 25215456163420793228817532426755612776233195629804639595464139387519380758863083054578895026430119077026335361562093069204673422777816119), (17273, 35626749544623070296184400940323553648687013809578763598846176006676076836501614931697548341778850471810856781144443466085892949342276416, 86706963772459988877218396686629781931928514487975880424223404636418929536122893725622309247347918351969302659826388662721575409911249028), (53492, 146491500065430600241959422437242113155646249078102279986866905098972149114239041753381052028136593483140732403793377462295773628778173171, 119053778142370737009742936647050167061105959995238685397344466089210101787375488104629529215364217097256697443914080360755546424166783707), (2143, 160197041723524714484585316801583794118149099607909216502952202088503825886924311639295217573680293791105588040957720837632765738474335196, 25125415955548173991415862683191842388889917866825734885102343892639246035566426451632660658067627818021840367932742331842604481756827266), (42840, 138446371217001455930632864340881129145907037216229685677548322198715772421672005853974561265596600934314832998289727297304266298708687481, 51937182988478978604559604655494591198218162676169209845460467183959421408025911499448663202675151979055131829854988183849792639960512739), (31574, 140907619580441837203353993015815723262636086929321897983222387083224448639590749001130220242503873152956095450257567640036743833863645369, 14861211240836304772265929588989271304305164815314523557684314931814372225994758452929294492240755771588707063283239591807884165834127306), (5234, 174717423445193925749609443524208891733558243455042792449747789110223319675508699976442995320424319289411229862406911140017073394269860439, 71496652563946724860439541491477936255623826955248402341337979955868006608775805694231784103483242733473615351529509027806916739280773453), (47430, 27539938464667840083438623116575643840759837394505310240607267595904541844572658609785234750848650855214162844778596754339043358300752291, 86991011227311768247830830784223672251184806704337787155473498898242472091820989881358103096154975387444510554084145426575529848166281819), (46857, 145116264164736089053031159256680781273089898536138251535144591069559458554979376513757822485832663886619047175106760418676354572899712572, 33668774315815086199717508946017818901919706145337622506560509181668077968855886276474634772741254291609236307931708095627830576571299970), (51608, 129074492487336095198474172178985563391043586360302256519262922930861094379837356574463226122354619737786518288273201781936520443449743074, 43206914426560370923643757176089168729686913859055652721885737190290253043762287208499467182835338375654675338797492957097946675465310560), (60173, 51928661321193227899128050107048260424981004134292914565270753392632426181577311421243118205448687165535352758487539896478956096055412465, 127537908965930416968117880558076218340649286369030534039229651174628912835913614583144478527409428326527949606124115260599424467214348632), (48855, 28309153837517596444618395403349847804725038303640122910582059619087845549314772220112966944148580278473391343040898222477811101906736652, 75961506452750152124914331551737372183475018713770888675579775828207116891065428896492685053687725264744977458013235894270378454662706586), (44252, 150529128194817043010466174824854604171113064800648143731651269579127165956238940927103013981915963626818272142850639188386914766658632637, 161743454455412305870018908782190126508470655876780035840860393006803742115846404682382769710340576173459806717673757832441618082308408390), (28661, 156149333493817802283978623351684989813051865184258746718250578895675217827383352259540518990842305083634076415687710886105346206893660510, 147953497491052450526267063721660005292381115109397458137418897967721272795649626494588077389547749498870242802435568437699603638419925657), (37857, 102153897404357154702390371426022958036703645510902467259767490131636498622982858481427453787092424140082510451900758940564118608453405894, 115917723026784421846396714397653117864001325025144891035841842466000318470343419739934274975104944522895098575426896086201909707627727906), (7444, 117007368984203697533665145919712013977920754357118360256862378357890018240790413864520973295861199065909480788852159510771000003939699817, 96641032156104846238630747532622741520113415114274781077637524922164010237346921693872938616055028881419772173986810832736469824248435937), (425, 55522179381276830367656725401480667742310750364972763293205007705057679740863383441554609260741981579517988723223843802542170838271140635, 36105075275268628017663164805862379200586897446093578576730845273333027459292662223720685673033139933463158325021767419791691738448610546), (13437, 108267452932697813429289961546018153606126148467538580880253539132381567521014577579630658110052034733695566370223467331983881163439521169, 76773323567046784256890117829876810038700932329258078896046908516316919467911561405483192878789332034483087942907077672184325895966002520), (22388, 127874245501493945095785960864137378638566032760066636770086823539333365295044927999019325379208153809719815095550587828573403460254593022, 146908948428209838545041330768618696971176938055345066454153823627275260588804793085026020922508385789771381530610462762718581958090246685), (5038, 152358247209591888649134800364441878030700620168026750372768009760899337778798159087410930200147999139565917197947987333521492803500102734, 94073519192769054659133725893925799853260796373115658763142493723052009942538459617511580842331191475025202250451556099004039836060358038), (62836, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, 0)], false, 87418359780603632143881110145189837578089350665888472545348390731713925538450735317296120561404684288538838826344970022772772642474620275⟩, ⟨47, 1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, [(240, 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001, 53434381273784938611084314446717319203058084891050447935890083199268755699276437630011411199186853962760366520953399988621925247191591200), (35653, 64427713371389948283921248168361065476046273643843881295404941044586501617670486078798735834038884257381174802583694644263662676673676494, 49322202169702446659623811044644021063287147012239134482575900483898789835343933432947639075493344034864852053444614176142090598572793226), (57671, 116547757844989236083870286503188281268974420373241116265946535262200036675988443073873228993741571998580240457232339889914954536723626286, 112380500918019635613945118486698882502368002917296093914212148562181820565272765155093603184100338974661491483231185019416720444606491416), (62506, 12110552770888383101861654614629897645277591458274791174053424485685356654027544760438406624159810020657074119406159941931924644775543447, 151969682224566966547184947361152584272068944390352849917409507809972025431334235784839357857234483228156064351659536103833776491892035031), (2895, 155182649189949145756105089622533015960328480201067046406921898092203080554610255779488976040119022525811643952613871942669768364418055933, 143166146222566790724427884436501340573286945826584770517642307201501860440338397713868259132613989725220139353567493159842360864592400736), (835, 84584098439778243801082548346104784997188228026661461484320861560882421456511817499086074897258216179019942671338058050161717798218923459, 76073011665415438561400013867592698866248043439460767481965154282704229794113727703531959647178703971924377394080826961512190789700680439), (8980, 55423725891098974136033562644340481495563060265934216390593836718860059628932553934909822601640486999659938157511616940089086083930748324, 83535950563942214817879150873936761154567802260418224661862386699923979778727825828846874319470793247931612778551375133771074191149611545), (37007, 170253379569088683364570065914281692912058929149028727156809950100722650000708180441407544289208346479118256967881057864633848092309121771, 2852053236061940927113784628688821357937132420233850766409001653671004806000791252014652860502345339914158945692615124639045727922311895), (36276, 167926388388155975396767023974805220747264893547272049926376183020430320703876082008469889802423548170233225724619117262233047164617197669, 147931813283456704084835763493776817148419449720140501477638721834388279241906320898058363180578519244851974235861612973816041721803247722), (34547, 120681022273862091885661536471440274454451894762033853919044197063199548836526889115880125918632134526066492564683276441887599813209013860, 68665993002532071507170313832008732315539397426723974948530541598618197430146257499814341174230242209524065702405744178248463662394496059), (41448, 27558932843685494543694349815807484518578174394395218694745397442746299695083904350790993421444168395275308591180118920995696379143389322, 81767887419625751992385071990998954928643196708993769970111460114578823784134784136394483712552789530951607776828457024623372943351025798), (4287, 24132249005792451604736473541902023092502169852449576336265419676968337493876484504324342192395241217553600397813712637585415451385197971, 49588374251779850086713547059815425337837422618360302702835091143088394502400320440230927864050984700410297476721508031880335815052592881), (20144, 7304245909465837067130277922507319922604119135909818431544471167924732928534225870245746772763700840540478915376787951388832190596338986, 98494344403715159993181185437652760129881921173120079267622957221622248533556093886890712178918193142162470967714781177984468037035567479), (63148, 85054344621572327596525383404868735406395487533849452491134741759637043875722358959742479621482251712837375723845406376773548687735039359, 45120192406819752886193610881945534206193747201723539008803735922509100889626637600165634301905899469801565746199459333537911304379683908), (10469, 33018296790430777468071240058418653870644811955705532789421956854160176609426455130933057390778520306113290672003807153709602759169448880, 169140225738237619310625569818063794809504414786227875702220593710281845587863254537458408481782774702973916310976806137814939928323298131), (29325, 130011788765085687818195718310488682223758930430343261285502965603875177258040131920125975091825150501865496576207423054901225478491227657, 117365081004259287810550092417873039360256440809487349439724890903966420703365055680037648856220096508636639942864945439955229116505737095), (28179, 31936396466087515259305180090977771589238270891780673496498582467916680060094207702528992055554205800263428347578885831995946595772568212, 130148015304819861347449024686679942567462729979517450010337269292878823583781161808549439473123534890152814576507757777351406717892109285), (37681, 59536882960820567480749557590298020662454495209183902550866598689495937829429842803595668028583779655575872186886340908056594485542529090, 64519726305738357268496166581574493666660794649617318235138430601138987844444792034717951524128617182315497476565556872335750298766875696), (54811, 54168003743245572237346381886112028191730714726635879945977835858461418002506114890905674031344065854982079744550063000947678569252773084, 141291027086792052761747189973959291237534962483895608245979679073541572573565621442616260376764281592332687313265132823874378320552753322), (32175, 163044926584938983011216474180964086152175576168962348622251359311343461054306004979190995826150034094319319144271407376985234785580242672, 150297975692907271933805116102871836608025897301591227178686507416754705290539217207353643618916252371811349067105259390258891550539651791), (22968, 123411103574479498231072282474219978394703790402661146635736138911353645275580102505342826516892098054837178201155220275650238255367658785, 169896906563832035076948123590346260730571433242883961883635879977435815764199117388254734106752854691493082209256457680698821828164911597), (57323, 58462699260579758463878549629361012270622524238991842727639988984088087477076996335758188853578691943569831437511600239393743989141002554, 143515912385236078980000920858445211837635077563719749425487224098281354981834624683078181601892528301115790019599415134691239530893406796), (10178, 125152836165134120315911434776748837167990986936216281243424289815676640697229074667732079344230669306600629781941438068744999576033132319, 125691422459014664809721165503283344716777087722992243391805582018880261466173500144465913016497565271609817736840101109641895733702094964), (14888, 58248784340188607483387326634419696885272467483960787694173597839189679190099095771423336212283052809785097075006913886828938043889472605, 172398127162130941974216011893073206260338874252472461979082802341862343680457715668959180196237949406113750630826037392919983937042531683), (850, 167173141024848939883470823443399059582859433624951733321061269239426774522507944128037855926815875363037455870571982508376078063034384118, 94631243459553396543336134979180918835108465444021505712004983281239879662918027890644449499573153509833385844660707112311242607574413528), (26874, 100938495598347785281892461762932963731934272348778784834556875558845958618567236067299628200277237909972732551676211725215652274793442009, 103500557654688898702161991127054545299632406119771222383546180751244676511755811067274359839916224297631638522239094091146893686120385408), (44776, 85603922820808733568288398194761585209675259233110721872026215901047213321214638657943994816291301376641866869116761722682095635846659131, 30221257119564321047784706452232363720881116454146921975901590242999413329075912475669677466091078883555451452241153153337054809066738684), (10077, 160612154890034680313474474604991354165410251233797146288412719045217236777389824879364773753582423046764145061766869595851192455864280457, 94416785668144718195930146602749408269492302274047324781465245537196330209345270513584965065052156925330357438316206983084552911926399004), (60136, 1, 0)], 145061692003556709892966448788055725297999097815085934496197871338087598814883455260350341150360575232271619286822572049943017367002519693, 78045884149470310974564344549182716240364465167329836202934144996905423717108368055636923424224552639733216390445041433429247438913568723, [(5, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240189, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240342), (7730, 50034632403006733581227096353345291911080465885714771010162804041653229329352152225197804234755613813228539104308031607733435031982583161, 61583661901594140333095867712299824858448444952822966531929167848569074301194664011131665394883501814840906455485531042435244522314824338), (33297, 164457952642471339152228967412039560557976459304338450945716831706040699974525401336347646297845712333685077373900126453345157557437711873, 156804856528038495690632335872371366552811824033944422390962347524504643042964160996777108159936859802819356214212637469876118166298007132), (57105, 153200397859645957019545344316597303576160893233567001431311806002839685786396975503919422236703099540945461643858242043881674639715878066, 92983332214407183953815912157515668081079942825243465197668095757697136892307808077747567393817484586338432103703248369762649742569633362), (15399, 62850163292373722870606297805844045756890306777704293866557857113298823799357771859002631379363937814864317381007278821578902552875281200, 52910857564951666920705948091968892110580515827373949235203087698419497035123287586239055610380354846899848965152986218910097776398095381), (53004, 117472596370384977257084988844897110173755459387665735702867977831810481543809155783043851641888957979769570955978693841695809971159182745, 75498052456466523873259270204370250213440425122483363657081392003587308867901499188483488931263453937110864699937016427768380423547666376), (21106, 115318041438545836302714338201862209590263747717238950578181597919660144375523194838540494282552764837574632209099870387824148014696104119, 90367993097279716442169049890348154086671456580459679015622380365351517249749331806777737242807556383360701858549906968037707314320578437), (53773, 151892176442325175097489388228350194138448926775142238891512310596772724189996469087721481980970018299322592347237264113023277171056569409, 565062444007641276930547799051298035295844347889509079530650366143176388099042013261638671617702180699527976136777608622496502862219789), (62124, 165103919846628992345453841654926260166400362303552082945408636079605558873078936534002777891450112990151984114673113747395493178088134714, 126920777938716269189417365270333603297597641065937227670540016254473995796329835157965917247023594627390414623639754811751046174113830008), (45355, 21245276652632201998817863866466666283729674970568458208319997919719699447894308811357537037400513744038968452664886214178842424243302592, 133356424291016202051773661304052428434208493868355137103777543766112891212069656520793136100930308836573600909746277897214273459686575479), (20403, 101484532631395075380722806953863263793401462227939990491246041162328497779323122862719617593922689505682278976464147956851792757740378826, 167816511758742320607607600515915286514172140036901837605147528407019380704687776037203839846547695246025036500359926807654994943077505816), (15429, 91801871091002517738451781659212446747837232222406500519075398121603276206886839409144727199571200793961131765460555912823078349963279485, 174021219749708317860474203232819435644168119152210528462475373486522694854668876320467245642815110504847478364764987574421325705706397383), (28316, 86264282000074379045510020198091819713656649368499624932660072735768511467483163367193980460224603827948100336774714398199230125639252611, 136337716424800554753893631381152121202765414870388115186977964983156494544985461861679149805120214325330081478138254534401070403918520199), (18076, 4723366834865429929575051988552168159182933475454954883417720045780422240704267113557908848114549909087873827654169543390433551196652177, 25978834196082174340520223590943149997573150219854810493385524328736048778023934751151327460110269259519188012817244426696461481969164042), (11377, 121944976152613916053304204180638834777799624221321737478134988739455103712874985996166347602508374954701778843913887164751999446561282322, 47528728447554930461979842892724822852226905283436537355464207734375373997379259652456250368436379487882093632818077327414812958837534834), (53610, 103201982456967725880518433639156295925897541449692295709741799494180719908314191699493548386968498476068670220000101753137051597015471949, 71841372277275302860196154587609452275968239561265885395939603680570812703077086532531701225706778625331556635428089538380774398940220463), (32670, 31529171664447545819994969805942600158415609512765457336431499393357210315811820470393495761042832327148585640125639324099032003846691931, 42272213103938525457337909614200805562703734475499253027077413415939965607868407724606513905996135550606096781447360644984331471700277000), (24506, 47931472458924536003341565863995348957955598098051518425884758076805165004018144863889910489287054770258603831322094789133955066262907481, 93107088193541734509983356349218489209474919394564188909083445932546401123339545314067213795966852828480301748710567463242191946887815527), (16504, 114077730230836831775471244811553640438239665171551283183534904453053619793921135276287549130194663061507729638962774225388917264237941856, 86072990853500778219035994538776930487664995137797840392009976716887501944052168562894213147474273830770091664219355100135180737728991815), (27177, 119758894503829414551287337610995415041113379781684943861531181099532291261931898127679305814724168881128511413580679934857283007506127435, 30538185550258032633928119427083047120995904983304737167729740334962544365652288233885224333597556866357793707176926344983073300720130670), (56264, 135325192290322503709470615523777709192800583347992181052105503440874336282109101790469689155203205144795523780736106116699486343456209748, 39445595358453544437320138139043279541343118913146889612002575877891922365253487559297929329041801163061437500087541529445253045471007998), (1219, 24369895319699174774767958404267227769862028067808079509945025312457831238037649415407452561632442462124170767417585883250919967572052184, 8937941139210779221638824280284218076920918662716463105623970185599256760709354756625255283704822454545351336805544406362271326762429238), (42048, 9718385220760397420457977248411788614256455006266545708790873558630685511759500016820163514673334263056504856968663551211081030761302356, 80794685375952241614735138778302063167488933239443102298355909604465439260825842588151552517762898134454603628483890388153683087785824038), (3105, 22038768582090598805311389250395808921255147056805042770617796392000137757580011024962617877451472228597946991254713466280617591444883645, 6013667763465638445829087729672101856606803973914994192969615167951416180012171082643828862611577646061493194034730812053631833156687855), (34877, 112783409145638427199663495787438255603722068576442735764677571903241452562617974887732455996953165514572514560238230326467708576596233226, 110540135043188145177046136944928542525074596009490252059743623427017014955927238107148327109307423943849122748855921059937019698085312842), (43797, 164652442344349097987774587577453553195789011215180261694082213649391285734197341895253821020229200543908292129157960325033102768326496810, 56522778939453946202436577629872498912919948385582865516962176846451708922016387319950733620537070023420521495469190127804644466981879513), (44178, 128863359667881420337285669490310300329102563362641858550317212806693685230551302119728508458347630811910146901443330610840617123280900111, 147302490953951538288388160827630213056217076518965191112584334283633089341979680067760190163606980641645790224619547178049293657227220839), (36468, 21932554141770658354716399411913414808688357105828124882539365053125422312611410452581813159531095666852794053143638076018133523909668115, 31138634012896990625947927957236207662881756290601624800412986171358437769278170013971780714631203546898797884482574515021575768751238787), (24984, 145061692003556709892966448788055725297999097815085934496197871338087598814883455260350341150360575232271619286822572049943017367002519693, 78045884149470310974564344549182716240364465167329836202934144996905423717108368055636923424224552639733216390445041433429247438913568723)], true, 173678674268660987868663598820297166669021451183011053775572421681501425415755288511894917095338278284107020924710305481603112334321908594⟩, ⟨2521, 1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, [(240, 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001, 53434381273784938611084314446717319203058084891050447935890083199268755699276437630011411199186853962760366520953399988621925247191591200), (35653, 64427713371389948283921248168361065476046273643843881295404941044586501617670486078798735834038884257381174802583694644263662676673676494, 49322202169702446659623811044644021063287147012239134482575900483898789835343933432947639075493344034864852053444614176142090598572793226), (57671, 116547757844989236083870286503188281268974420373241116265946535262200036675988443073873228993741571998580240457232339889914954536723626286, 112380500918019635613945118486698882502368002917296093914212148562181820565272765155093603184100338974661491483231185019416720444606491416), (62506, 12110552770888383101861654614629897645277591458274791174053424485685356654027544760438406624159810020657074119406159941931924644775543447, 151969682224566966547184947361152584272068944390352849917409507809972025431334235784839357857234483228156064351659536103833776491892035031), (2895, 155182649189949145756105089622533015960328480201067046406921898092203080554610255779488976040119022525811643952613871942669768364418055933, 143166146222566790724427884436501340573286945826584770517642307201501860440338397713868259132613989725220139353567493159842360864592400736), (835, 84584098439778243801082548346104784997188228026661461484320861560882421456511817499086074897258216179019942671338058050161717798218923459, 76073011665415438561400013867592698866248043439460767481965154282704229794113727703531959647178703971924377394080826961512190789700680439), (8980, 55423725891098974136033562644340481495563060265934216390593836718860059628932553934909822601640486999659938157511616940089086083930748324, 83535950563942214817879150873936761154567802260418224661862386699923979778727825828846874319470793247931612778551375133771074191149611545), (37007, 170253379569088683364570065914281692912058929149028727156809950100722650000708180441407544289208346479118256967881057864633848092309121771, 2852053236061940927113784628688821357937132420233850766409001653671004806000791252014652860502345339914158945692615124639045727922311895), (36276, 167926388388155975396767023974805220747264893547272049926376183020430320703876082008469889802423548170233225724619117262233047164617197669, 147931813283456704084835763493776817148419449720140501477638721834388279241906320898058363180578519244851974235861612973816041721803247722), (34547, 120681022273862091885661536471440274454451894762033853919044197063199548836526889115880125918632134526066492564683276441887599813209013860, 68665993002532071507170313832008732315539397426723974948530541598618197430146257499814341174230242209524065702405744178248463662394496059), (41448, 27558932843685494543694349815807484518578174394395218694745397442746299695083904350790993421444168395275308591180118920995696379143389322, 81767887419625751992385071990998954928643196708993769970111460114578823784134784136394483712552789530951607776828457024623372943351025798), (4287, 24132249005792451604736473541902023092502169852449576336265419676968337493876484504324342192395241217553600397813712637585415451385197971, 49588374251779850086713547059815425337837422618360302702835091143088394502400320440230927864050984700410297476721508031880335815052592881), (20144, 7304245909465837067130277922507319922604119135909818431544471167924732928534225870245746772763700840540478915376787951388832190596338986, 98494344403715159993181185437652760129881921173120079267622957221622248533556093886890712178918193142162470967714781177984468037035567479), (63148, 85054344621572327596525383404868735406395487533849452491134741759637043875722358959742479621482251712837375723845406376773548687735039359, 45120192406819752886193610881945534206193747201723539008803735922509100889626637600165634301905899469801565746199459333537911304379683908), (10469, 33018296790430777468071240058418653870644811955705532789421956854160176609426455130933057390778520306113290672003807153709602759169448880, 169140225738237619310625569818063794809504414786227875702220593710281845587863254537458408481782774702973916310976806137814939928323298131), (29325, 130011788765085687818195718310488682223758930430343261285502965603875177258040131920125975091825150501865496576207423054901225478491227657, 117365081004259287810550092417873039360256440809487349439724890903966420703365055680037648856220096508636639942864945439955229116505737095), (28179, 31936396466087515259305180090977771589238270891780673496498582467916680060094207702528992055554205800263428347578885831995946595772568212, 130148015304819861347449024686679942567462729979517450010337269292878823583781161808549439473123534890152814576507757777351406717892109285), (37681, 59536882960820567480749557590298020662454495209183902550866598689495937829429842803595668028583779655575872186886340908056594485542529090, 64519726305738357268496166581574493666660794649617318235138430601138987844444792034717951524128617182315497476565556872335750298766875696), (54811, 54168003743245572237346381886112028191730714726635879945977835858461418002506114890905674031344065854982079744550063000947678569252773084, 141291027086792052761747189973959291237534962483895608245979679073541572573565621442616260376764281592332687313265132823874378320552753322), (32175, 163044926584938983011216474180964086152175576168962348622251359311343461054306004979190995826150034094319319144271407376985234785580242672, 150297975692907271933805116102871836608025897301591227178686507416754705290539217207353643618916252371811349067105259390258891550539651791), (22968, 123411103574479498231072282474219978394703790402661146635736138911353645275580102505342826516892098054837178201155220275650238255367658785, 169896906563832035076948123590346260730571433242883961883635879977435815764199117388254734106752854691493082209256457680698821828164911597), (57323, 58462699260579758463878549629361012270622524238991842727639988984088087477076996335758188853578691943569831437511600239393743989141002554, 143515912385236078980000920858445211837635077563719749425487224098281354981834624683078181601892528301115790019599415134691239530893406796), (10178, 125152836165134120315911434776748837167990986936216281243424289815676640697229074667732079344230669306600629781941438068744999576033132319, 125691422459014664809721165503283344716777087722992243391805582018880261466173500144465913016497565271609817736840101109641895733702094964), (14888, 58248784340188607483387326634419696885272467483960787694173597839189679190099095771423336212283052809785097075006913886828938043889472605, 172398127162130941974216011893073206260338874252472461979082802341862343680457715668959180196237949406113750630826037392919983937042531683), (850, 167173141024848939883470823443399059582859433624951733321061269239426774522507944128037855926815875363037455870571982508376078063034384118, 94631243459553396543336134979180918835108465444021505712004983281239879662918027890644449499573153509833385844660707112311242607574413528), (26874, 100938495598347785281892461762932963731934272348778784834556875558845958618567236067299628200277237909972732551676211725215652274793442009, 103500557654688898702161991127054545299632406119771222383546180751244676511755811067274359839916224297631638522239094091146893686120385408), (44776, 85603922820808733568288398194761585209675259233110721872026215901047213321214638657943994816291301376641866869116761722682095635846659131, 30221257119564321047784706452232363720881116454146921975901590242999413329075912475669677466091078883555451452241153153337054809066738684), (10077, 160612154890034680313474474604991354165410251233797146288412719045217236777389824879364773753582423046764145061766869595851192455864280457, 94416785668144718195930146602749408269492302274047324781465245537196330209345270513584965065052156925330357438316206983084552911926399004), (60136, 1, 0)], 15648230437031278471246783002429283451834251217089786824701703590949917518725459253981948642883521466928805564717174245356013147566780228, 22023114609296105458986402363489292030904083127961195798307965893130275150431297613646226887275723665020629074400055066208926892724925343, [(6253, 140508658406680887737282788700306278479012149337399014624017985715522320456464624219383980090351585452459895314570602504551294578827326562, 67708674321118474181813869049636162837039601411372097966319312198437870318880186023495035946342896819419884770622354866762913323315850179), (12500, 84665562135207365791014734265396368271130813577206336853182773273067419069467869389851073279523999700843483385649490344529526068443995169, 28953775077132422230622360431169478122446046379336347433414825724729643868903976985004103221173642699651072986260520899544227992532653461), (63741, 49057570999661331847451948544705710115130657828411763085110119443973977049152668041831133913469984214257573197733803954133766925389516847, 54286752869028260324760394049923437444756604143952886314335392597261811027846609739979493928124032171702384765408226473859527464732530839), (4706, 81828426452405900984654656174221419047623325126665261834232348032854177742859235821677810687347214200348806892815422439515008147707188395, 15649276018314622262109564370971080526002671450008296528048732469880170014918351600674238908040301892446399594509558160780729984172055413), (28206, 153738732805401211665147546810156267828437831421578624999336388790513432974706619670418450250629997961354377488735098180731352475081458067, 127633505732072361618425578849802501045313628788728350066348558730628836364499355936524844767952842985512836148422116338529990506395203104), (1797, 17674308808195551224607268704846507320659176077159342785596973114951026923030137412730454861830456955883025982721677349894391250071900323, 153113645617045827577585941902834252677578195384262638099698984177563582520565912423263938062293285659447366111252221874598897114399125801), (18913, 170655609270484525784756217743604530607837961178844217486960149681703399051632503707830628488054044566215544759846737441832082704116267122, 10082067282468694915891324603498542590154042464223670704433786468736341317697574661629720243043240809757011463734955188391930656889595109), (52162, 153683934525545814079197038122753322403639879495504285849706970817458901380917732034093989146139352233632290843452165931853110524750766167, 20478570521377828157205860629907407591264385980132279788367812035373306124132503548627385431325922326649051775725824585471771269578510821), (28349, 5414414394497335090973891234544915612980117806092064803290534808142323015280033378577493806167352051694751276515077703709795193297860191, 62928002893386194329241054656243839553957092402667698518991337913113143218203243691919867305368743589210297608608485877956683723143725613), (24920, 87085114963788896856546048656819284118827769547100585703211220601730824391672946338981532702985163201828692197397053134117731793478533583, 98289587292457340557183298051649825687331730446159563151206708965742671354704062926390631850336762134171994382592628464470482430757229591), (42011, 72491724586978056496613641008971706989471688694896238539785600988676317805580605733263399523306513848171150615203387827897194363033969474, 52602038686458668242759076559449498169999373328744883477292764800989100833907382106405066715067374497015210110351979490496997397551660985), (19037, 131728844055784948472481053982107440397452606897342871922399075289425540336660349277016687982408996570672298503437525829664270217022553442, 174103937241604335580621340887749766865183048964300731016907890887237224763133837910605134392408426557406963026132010281355770438169836461), (5718, 16181043902792246461551490501718015806311388491067310608175994963749980373528075898342582214089113434357584194730119040409365915327929409, 54650602333242521916317858096464791870773397338289339038006586922044758467692486802610186422886449429811727900579224761169933311306899065), (11806, 147182690492448119314757657788514503204785958109618574672535964913519804983494630215722900773123160425985624082899925026472348933064002570, 53738130757933333438173782941210738410723476944170119507573782054755839635883546320750007237532083085698626103637379320481651832898933519), (23070, 150636301067469077357764539458438826729906930167682333533127811562012326700013190968978524693356125571278948272729778696937701712025962744, 15436769135776447445948953984197401146018639482206435763644311900757258353120250487977229403263238225528665600134382482467244251341260878), (7472, 77637333446107644180012644883142947020355394566673917509877758947119999109144788506257864681982041184294762293078582041562317496605742559, 38871737493967319745939125684966081313806001623591583515424546461058330369086341695999235285906636560290012755927704541557483522483841673), (2588, 17449518537666992030357190798621592573420911384210313663637882444000064572526956783875989186979523773238555544639711771817671581949723521, 12237731927203381956977365443919097136371168341528630808801327512995741704090174471417101105599932520683611115021537849980020432037606437), (36338, 57895274085597882449221806859103170469272914548580625341609555534011578339755766495453153616295882848007796653029189262798211398526156000, 117491524576565229695335188129003918498494526831467813720231406051722499566683972448925501774647922452543951304559458430036688464462728423), (13140, 133213328952890354048461928959082463043890998301533812020079050771025645546915278582424310797585235879799800225775313767019348916029536492, 44110104219778751641216959129343351972204857096698767183877276092426432946253587833396441566629076446603003250004953834434556121196254582), (49791, 169407391192364144895953594455410386251429474442841807768249257523171634591124830299313480371473673272470184467491344005621749395668192157, 11174585238630686505141016177998479771598643973394880682314422532283044082458050079506511512834829014615632724576044693207322517301229431), (33739, 159278133147450040204376957057459228165892004134330662343643265781471309131380744842367943325324173024596420926334897080853006266104305617, 132263714079222771568046131784409950677677990821150578609980727107724306461512225088641380196332223083266693273842134540635028722334183839), (38894, 25273103767066555497500844743665336866969451679387112579427014999444534172271230692917803032875867339493997135583773495981030680088566910, 32739770018635032971356289561175980385357903295109680839463052438769329428044817074588360233303867193083131761901059896483886705193639083), (6764, 146978890936716814236659210972704613810490491789726320354739294786088814479450220152307283893809772335436538357203500412763481438078225302, 140557638373943131042218452349817369716327457093527800114357716557677182603310242449441275733708150670194352856580329189548670975807797928), (57295, 33313969892756534691610786103921765972755162457641873973206935122390596197079576274028761577465513991598006444766851174464977284331869534, 6542163781360696338700497606154412431927911533331754979630141455729186211706796281954678341293785846088890631243975337789775458955147410), (38978, 106452901224854559019287306994490879985614003043418967029982454609835251299716703304624983197618423550027512935249104336384661954411271107, 141884414981026430180343041698302010854340394138322437318776484287128123153981867489394303965254763764356653373507948939212441742504704888), (46810, 64057901258449729038649443733323504588233600996164816871501326709231394093321080357106394249033339701076053543191064516889002735420103356, 5038704399769904066925726471088098097902233420673332865957211065046005181315916928115112788722318686253529219164295902566766558700409467), (40713, 25478415002676951633307828221994460792982656174421722229423665271687271901936591633806017376809259861113769566843017115036197934795353109, 129235839837225660431231416621112692501202916453962484328027815367082085192107783742465893456262119447027477730086229379018806664021147440), (51496, 15648230437031278471246783002429283451834251217089786824701703590949917518725459253981948642883521466928805564717174245356013147566780228, 22023114609296105458986402363489292030904083127961195798307965893130275150431297613646226887275723665020629074400055066208926892724925343)], true, 139072386646132766964249276966289357789173201734896349882969931719477638837104142910827941311188819529976899043882773532294782955917272058⟩, ⟨13896143, 1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, [(240, 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001, 53434381273784938611084314446717319203058084891050447935890083199268755699276437630011411199186853962760366520953399988621925247191591200), (35653, 64427713371389948283921248168361065476046273643843881295404941044586501617670486078798735834038884257381174802583694644263662676673676494, 49322202169702446659623811044644021063287147012239134482575900483898789835343933432947639075493344034864852053444614176142090598572793226), (57671, 116547757844989236083870286503188281268974420373241116265946535262200036675988443073873228993741571998580240457232339889914954536723626286, 112380500918019635613945118486698882502368002917296093914212148562181820565272765155093603184100338974661491483231185019416720444606491416), (62506, 12110552770888383101861654614629897645277591458274791174053424485685356654027544760438406624159810020657074119406159941931924644775543447, 151969682224566966547184947361152584272068944390352849917409507809972025431334235784839357857234483228156064351659536103833776491892035031), (2895, 155182649189949145756105089622533015960328480201067046406921898092203080554610255779488976040119022525811643952613871942669768364418055933, 143166146222566790724427884436501340573286945826584770517642307201501860440338397713868259132613989725220139353567493159842360864592400736), (835, 84584098439778243801082548346104784997188228026661461484320861560882421456511817499086074897258216179019942671338058050161717798218923459, 76073011665415438561400013867592698866248043439460767481965154282704229794113727703531959647178703971924377394080826961512190789700680439), (8980, 55423725891098974136033562644340481495563060265934216390593836718860059628932553934909822601640486999659938157511616940089086083930748324, 83535950563942214817879150873936761154567802260418224661862386699923979778727825828846874319470793247931612778551375133771074191149611545), (37007, 170253379569088683364570065914281692912058929149028727156809950100722650000708180441407544289208346479118256967881057864633848092309121771, 2852053236061940927113784628688821357937132420233850766409001653671004806000791252014652860502345339914158945692615124639045727922311895), (36276, 167926388388155975396767023974805220747264893547272049926376183020430320703876082008469889802423548170233225724619117262233047164617197669, 147931813283456704084835763493776817148419449720140501477638721834388279241906320898058363180578519244851974235861612973816041721803247722), (34547, 120681022273862091885661536471440274454451894762033853919044197063199548836526889115880125918632134526066492564683276441887599813209013860, 68665993002532071507170313832008732315539397426723974948530541598618197430146257499814341174230242209524065702405744178248463662394496059), (41448, 27558932843685494543694349815807484518578174394395218694745397442746299695083904350790993421444168395275308591180118920995696379143389322, 81767887419625751992385071990998954928643196708993769970111460114578823784134784136394483712552789530951607776828457024623372943351025798), (4287, 24132249005792451604736473541902023092502169852449576336265419676968337493876484504324342192395241217553600397813712637585415451385197971, 49588374251779850086713547059815425337837422618360302702835091143088394502400320440230927864050984700410297476721508031880335815052592881), (20144, 7304245909465837067130277922507319922604119135909818431544471167924732928534225870245746772763700840540478915376787951388832190596338986, 98494344403715159993181185437652760129881921173120079267622957221622248533556093886890712178918193142162470967714781177984468037035567479), (63148, 85054344621572327596525383404868735406395487533849452491134741759637043875722358959742479621482251712837375723845406376773548687735039359, 45120192406819752886193610881945534206193747201723539008803735922509100889626637600165634301905899469801565746199459333537911304379683908), (10469, 33018296790430777468071240058418653870644811955705532789421956854160176609426455130933057390778520306113290672003807153709602759169448880, 169140225738237619310625569818063794809504414786227875702220593710281845587863254537458408481782774702973916310976806137814939928323298131), (29325, 130011788765085687818195718310488682223758930430343261285502965603875177258040131920125975091825150501865496576207423054901225478491227657, 117365081004259287810550092417873039360256440809487349439724890903966420703365055680037648856220096508636639942864945439955229116505737095), (28179, 31936396466087515259305180090977771589238270891780673496498582467916680060094207702528992055554205800263428347578885831995946595772568212, 130148015304819861347449024686679942567462729979517450010337269292878823583781161808549439473123534890152814576507757777351406717892109285), (37681, 59536882960820567480749557590298020662454495209183902550866598689495937829429842803595668028583779655575872186886340908056594485542529090, 64519726305738357268496166581574493666660794649617318235138430601138987844444792034717951524128617182315497476565556872335750298766875696), (54811, 54168003743245572237346381886112028191730714726635879945977835858461418002506114890905674031344065854982079744550063000947678569252773084, 141291027086792052761747189973959291237534962483895608245979679073541572573565621442616260376764281592332687313265132823874378320552753322), (32175, 163044926584938983011216474180964086152175576168962348622251359311343461054306004979190995826150034094319319144271407376985234785580242672, 150297975692907271933805116102871836608025897301591227178686507416754705290539217207353643618916252371811349067105259390258891550539651791), (22968, 123411103574479498231072282474219978394703790402661146635736138911353645275580102505342826516892098054837178201155220275650238255367658785, 169896906563832035076948123590346260730571433242883961883635879977435815764199117388254734106752854691493082209256457680698821828164911597), (57323, 58462699260579758463878549629361012270622524238991842727639988984088087477076996335758188853578691943569831437511600239393743989141002554, 143515912385236078980000920858445211837635077563719749425487224098281354981834624683078181601892528301115790019599415134691239530893406796), (10178, 125152836165134120315911434776748837167990986936216281243424289815676640697229074667732079344230669306600629781941438068744999576033132319, 125691422459014664809721165503283344716777087722992243391805582018880261466173500144465913016497565271609817736840101109641895733702094964), (14888, 58248784340188607483387326634419696885272467483960787694173597839189679190099095771423336212283052809785097075006913886828938043889472605, 172398127162130941974216011893073206260338874252472461979082802341862343680457715668959180196237949406113750630826037392919983937042531683), (850, 167173141024848939883470823443399059582859433624951733321061269239426774522507944128037855926815875363037455870571982508376078063034384118, 94631243459553396543336134979180918835108465444021505712004983281239879662918027890644449499573153509833385844660707112311242607574413528), (26874, 100938495598347785281892461762932963731934272348778784834556875558845958618567236067299628200277237909972732551676211725215652274793442009, 103500557654688898702161991127054545299632406119771222383546180751244676511755811067274359839916224297631638522239094091146893686120385408), (44776, 85603922820808733568288398194761585209675259233110721872026215901047213321214638657943994816291301376641866869116761722682095635846659131, 30221257119564321047784706452232363720881116454146921975901590242999413329075912475669677466091078883555451452241153153337054809066738684), (10077, 160612154890034680313474474604991354165410251233797146288412719045217236777389824879364773753582423046764145061766869595851192455864280457, 94416785668144718195930146602749408269492302274047324781465245537196330209345270513584965065052156925330357438316206983084552911926399004), (60136, 1, 0)], 109645995695508902612923480645301902911213582130891474525499104692198794648723285541673765793005540862168905859918846140415837916893687796, 77341959450584661411506699002251649183739998995440535817924661603034152076665578177927268750878947004211809024054714226209289027689887252, [(1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550), (8810, 161121287933045848530750423379773762223980267312666505618639281853744491210650363319417064029415918900661221572549336257508584945641301055, 144876972803759010879964495982630312513540974764256177950092024706222429607361684111806219468418087488168728808634630416437249891106256122), (28844, 54269548342812602821484132541826266839128917020640656260773996947974514482966059517484489853238405246837172365858477434613892502410810231, 32500665913668755312004172887361483333432950978060524944328770024124298293518393074674056030678903431537251672378893265323345665463719760), (64535, 149341991306941764640722322016620821593390324455805298450485222386174889528120029262275570967220442349353801799408136598968407292124776156, 125138190169211826711522462052308382173019605468250760863138811235606524991525372682256326564204594511539390847505569736704156898377918250), (30103, 29144091834411747109570715972310380031879675173648307362875004097344574900970717013216879715372447533986388667156026906453570573425493878, 137892529949423546032751195596846726508523586552238657829447072135355976359872545984814674155497271608371119208451787651040896463934017202), (12555, 18825791094223097138875707112212145411200811325910552878596561499566547328004422964026899023858060744042362066189939265969251176362854942, 158438882780360642217304607568758242755880385495332451625192133516237624981163465326307062068002004203672983960253075252656427293588434377), (13937, 58531204100357011661835973107745983998568822763076064159477146701262448422556821176159229148970375992708470113121766439396314775147841067, 44358876965915482566680773601740317628930295645735428694022760359401484398790893016108854944023164510364908629492997388707823730046148949), (41283, 111019741835041558409224338512999328414527850770705989687688727056339662534243103324287462160503316228448734344890711248684491125653206331, 74712469361369111363866850996504155512691471884417852220204319548617938415430142384236419511251841410997630000361591698421224308855336218), (41664, 38158677727139567029860407670607461273674590469557801129269174453461592278501973715183193977156834047008479211147822953049926298591501592, 86050273317617935613279188008265053842498928710385878749057102187077165981210106947764738577976673927352079190654094741659477126399637514), (23235, 85986609598348665662028313405564254499230275628522481760147994642453575274726126721934305090843600703797919483277045408554547455898047577, 94482739823413285339333239609841214601348920804107959479051684714886643704488608463028377187194639902662963356544570398995552899514566549), (58535, 64713408423071442229506983721616474969591426126712494634009095891979337878736449303635372879410618285091291944881393386178363786339835810, 161003710965679111995324641946661766741452882380635489153100144914786222363363053481366289794949594252486775451378376817842306794570788979), (13694, 73843990179067685952485848233846948438368737167790994953516805969039042045599244978730563988607623389562326686332575699588506223409032386, 87162491584170431086715382282693216497437714078217399421033719260511880082100103011780014369257622459672186824429364318171574006692262929), (25228, 173785692390176385348623228727261861728299616891488633178533415639731973186339759992315654743314103164321995892292135043397160608774660789, 74759654136349138534464865384091210057326652933471227247436826043882116653499678421935956207301892614394042553653612130344030381746366072), (7528, 5139943877006728977271936459451108741386654998567002484252767034052514512227999034937222547647699823460818682406137356455801066625477983, 73301174103987788903402830569951448286965664871354958149575378916707002156150107571016442649169615585769378282233322832438777211430499005), (17223, 10407438141068131749535457326828216424699790182315305989331811416431545425154912138016148502564589538929051379860359159925724522132943973, 116819055824101119632101394984067195641418691059883062311499705613226870388253285480722844995230733278198642585764835206357474218994687602), (33859, 153107788593193376814573974989035038269257657847496360881477848233704254639371018614488991376280840411245317088346524696742779402095266830, 34402073245091320839415638565251725408131509189634722220572566571163203525081063542724457190964482307678154938814970147951646358880440745), (46710, 140566325427627146004785312909610379042298551736784637844663318591320838220777631128270765719283319991560635703500089048445822450333085303, 91208556325298148480462166864412939609413724727223275633406058721801788618561565676048450038660054405448738911044577583020407420163503037), (15110, 32562229296767234872712015857003362150241106503725127211713242347790342882551388846962291459477285746611893850069905208099374527343783349, 91736250735898685582590433959546052192168988626809969117732556510607110940652884948374451806566973462614051692193262512013043485584783015), (43548, 149187194356978766189887967244502326462454664696326484523943169073720934264886000243614667743421216120939587850329221129710831212790210014, 104077997831791575140831089254478156754503391862078937925156307796169323279028994695987196128448233542512878624301854856230014511211527074), (43566, 15226034311741845605597992002258425283922437574459900305847188701083868994146875856623294183908006122689018287951061345816101007086065054, 37969110088319856287495927707428653094561441959015785228800954739457583603645649744972433090153912032569835009936445759727957501187731146), (34037, 14067942471344925958360372670444671350148515097470983863516496024881911771046072523041359838000625258857842769751977158528417453779976650, 24934033572706843103624004294549464470711454605015315931763871722375903605136446964712682981214808430226048833420213233472805549660480118), (42885, 41816572040020959281946767839117985524128295905339822820543433697818327692102918301820879213114117963873076743794922865146852219275670271, 102321725724528040410356370994692034642019205184584001516884464253003271181293672082675713823070211789939196019335729293219136452841489458), (20097, 5377663720817723651988503578026594737405597948762630139493525906798035506557141107451852814914056411970783211429822956411928730027435629, 34405070822305393823469359786867667979386913162478976959037159847851074742496319028643550686820012839663895402669174346001502105699918293), (30046, 95861984952415151364932159711304022649047403963716056217094764944107787651363493314385926355248448668157022607165992618000332051813910009, 142297286956167963544712566006836414231637265412679329755189717216228268123092453041032248721878547620373677863634424768044450188744498028), (40119, 70302270515430039388041641917805880776750429876980590188667195982175047616702239084662820848655953879251261822441794681767467506034892347, 102936418223964907705986769411594855489078482262913413938784498978175559453171547600315183650480952242573840908913415200497600164461745366), (60349, 58595747939707761868253368588402102602853828732216616912815250945685328869907223344079195752866724430217256712243748502159155080559979465, 21784294792078897081687138415579653905090691313855275400974304518499840263929263324284368769475598602266225694137177432632929511490773768), (36292, 161968858866168469157493992653561760245916022094807656511227827076289895396720799666194613221328785313149613174740080950975965200459924900, 55127108595917345299666993492866919877099642169567223310522359897858876786101191984762715048193479432979820677804944858035254643436309425), (26776, 109645995695508902612923480645301902911213582130891474525499104692198794648723285541673765793005540862168905859918846140415837916893687796, 77341959450584661411506699002251649183739998995440535817924661603034152076665578177927268750878947004211809024054714226209289027689887252)], true, 53344661871782623388432494739424116155246273992963969222388147678749934018841648247757112885156715857187474373750667550714903021611563190⟩, ⟨208125523, 1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, [(240, 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001, 53434381273784938611084314446717319203058084891050447935890083199268755699276437630011411199186853962760366520953399988621925247191591200), (35653, 64427713371389948283921248168361065476046273643843881295404941044586501617670486078798735834038884257381174802583694644263662676673676494, 49322202169702446659623811044644021063287147012239134482575900483898789835343933432947639075493344034864852053444614176142090598572793226), (57671, 116547757844989236083870286503188281268974420373241116265946535262200036675988443073873228993741571998580240457232339889914954536723626286, 112380500918019635613945118486698882502368002917296093914212148562181820565272765155093603184100338974661491483231185019416720444606491416), (62506, 12110552770888383101861654614629897645277591458274791174053424485685356654027544760438406624159810020657074119406159941931924644775543447, 151969682224566966547184947361152584272068944390352849917409507809972025431334235784839357857234483228156064351659536103833776491892035031), (2895, 155182649189949145756105089622533015960328480201067046406921898092203080554610255779488976040119022525811643952613871942669768364418055933, 143166146222566790724427884436501340573286945826584770517642307201501860440338397713868259132613989725220139353567493159842360864592400736), (835, 84584098439778243801082548346104784997188228026661461484320861560882421456511817499086074897258216179019942671338058050161717798218923459, 76073011665415438561400013867592698866248043439460767481965154282704229794113727703531959647178703971924377394080826961512190789700680439), (8980, 55423725891098974136033562644340481495563060265934216390593836718860059628932553934909822601640486999659938157511616940089086083930748324, 83535950563942214817879150873936761154567802260418224661862386699923979778727825828846874319470793247931612778551375133771074191149611545), (37007, 170253379569088683364570065914281692912058929149028727156809950100722650000708180441407544289208346479118256967881057864633848092309121771, 2852053236061940927113784628688821357937132420233850766409001653671004806000791252014652860502345339914158945692615124639045727922311895), (36276, 167926388388155975396767023974805220747264893547272049926376183020430320703876082008469889802423548170233225724619117262233047164617197669, 147931813283456704084835763493776817148419449720140501477638721834388279241906320898058363180578519244851974235861612973816041721803247722), (34547, 120681022273862091885661536471440274454451894762033853919044197063199548836526889115880125918632134526066492564683276441887599813209013860, 68665993002532071507170313832008732315539397426723974948530541598618197430146257499814341174230242209524065702405744178248463662394496059), (41448, 27558932843685494543694349815807484518578174394395218694745397442746299695083904350790993421444168395275308591180118920995696379143389322, 81767887419625751992385071990998954928643196708993769970111460114578823784134784136394483712552789530951607776828457024623372943351025798), (4287, 24132249005792451604736473541902023092502169852449576336265419676968337493876484504324342192395241217553600397813712637585415451385197971, 49588374251779850086713547059815425337837422618360302702835091143088394502400320440230927864050984700410297476721508031880335815052592881), (20144, 7304245909465837067130277922507319922604119135909818431544471167924732928534225870245746772763700840540478915376787951388832190596338986, 98494344403715159993181185437652760129881921173120079267622957221622248533556093886890712178918193142162470967714781177984468037035567479), (63148, 85054344621572327596525383404868735406395487533849452491134741759637043875722358959742479621482251712837375723845406376773548687735039359, 45120192406819752886193610881945534206193747201723539008803735922509100889626637600165634301905899469801565746199459333537911304379683908), (10469, 33018296790430777468071240058418653870644811955705532789421956854160176609426455130933057390778520306113290672003807153709602759169448880, 169140225738237619310625569818063794809504414786227875702220593710281845587863254537458408481782774702973916310976806137814939928323298131), (29325, 130011788765085687818195718310488682223758930430343261285502965603875177258040131920125975091825150501865496576207423054901225478491227657, 117365081004259287810550092417873039360256440809487349439724890903966420703365055680037648856220096508636639942864945439955229116505737095), (28179, 31936396466087515259305180090977771589238270891780673496498582467916680060094207702528992055554205800263428347578885831995946595772568212, 130148015304819861347449024686679942567462729979517450010337269292878823583781161808549439473123534890152814576507757777351406717892109285), (37681, 59536882960820567480749557590298020662454495209183902550866598689495937829429842803595668028583779655575872186886340908056594485542529090, 64519726305738357268496166581574493666660794649617318235138430601138987844444792034717951524128617182315497476565556872335750298766875696), (54811, 54168003743245572237346381886112028191730714726635879945977835858461418002506114890905674031344065854982079744550063000947678569252773084, 141291027086792052761747189973959291237534962483895608245979679073541572573565621442616260376764281592332687313265132823874378320552753322), (32175, 163044926584938983011216474180964086152175576168962348622251359311343461054306004979190995826150034094319319144271407376985234785580242672, 150297975692907271933805116102871836608025897301591227178686507416754705290539217207353643618916252371811349067105259390258891550539651791), (22968, 123411103574479498231072282474219978394703790402661146635736138911353645275580102505342826516892098054837178201155220275650238255367658785, 169896906563832035076948123590346260730571433242883961883635879977435815764199117388254734106752854691493082209256457680698821828164911597), (57323, 58462699260579758463878549629361012270622524238991842727639988984088087477076996335758188853578691943569831437511600239393743989141002554, 143515912385236078980000920858445211837635077563719749425487224098281354981834624683078181601892528301115790019599415134691239530893406796), (10178, 125152836165134120315911434776748837167990986936216281243424289815676640697229074667732079344230669306600629781941438068744999576033132319, 125691422459014664809721165503283344716777087722992243391805582018880261466173500144465913016497565271609817736840101109641895733702094964), (14888, 58248784340188607483387326634419696885272467483960787694173597839189679190099095771423336212283052809785097075006913886828938043889472605, 172398127162130941974216011893073206260338874252472461979082802341862343680457715668959180196237949406113750630826037392919983937042531683), (850, 167173141024848939883470823443399059582859433624951733321061269239426774522507944128037855926815875363037455870571982508376078063034384118, 94631243459553396543336134979180918835108465444021505712004983281239879662918027890644449499573153509833385844660707112311242607574413528), (26874, 100938495598347785281892461762932963731934272348778784834556875558845958618567236067299628200277237909972732551676211725215652274793442009, 103500557654688898702161991127054545299632406119771222383546180751244676511755811067274359839916224297631638522239094091146893686120385408), (44776, 85603922820808733568288398194761585209675259233110721872026215901047213321214638657943994816291301376641866869116761722682095635846659131, 30221257119564321047784706452232363720881116454146921975901590242999413329075912475669677466091078883555451452241153153337054809066738684), (10077, 160612154890034680313474474604991354165410251233797146288412719045217236777389824879364773753582423046764145061766869595851192455864280457, 94416785668144718195930146602749408269492302274047324781465245537196330209345270513584965065052156925330357438316206983084552911926399004), (60136, 1, 0)], 140032283568053452635631388315873998556696257237841343790513511747903790607023436638795693549401597087076503718315302816769316815519781767, 48860998623736615106718527681190358444895376176649643663627775867108057949256777588005465463210994305706302029739114489875476124786980798, [(4963, 21193483823975974634995845929813442520403770930505000154156708350722943535014879200004981276845339513543741118814126905986345761762647620, 81077804973288378302867075956808703161851627687483687363381147288230757966615231151268987565954664965649401489256876039169470831688592368), (63541, 60538479966295965139605479418780924539208661590183183569135256232133042488184093050006990915426945682862268740048978180564870812233465443, 26530794963618640096695161966036452665159446760047768658037298033635031908036507807673528584953952175447999309981673536941218062798172744), (65131, 40706746176908506488622968934900424087005244536111881477425901073107813612326868195545579301942167336059937765010508510003173459005831011, 6795580981289910144874283636127198862753191632825562594102711817721114263134725514427296328696990038368346420224388107557108509319951158), (35827, 11419784599193924599592454532661264219286913299408658347357121144737045366864605266817464437282862048816764776701023663806167007703638577, 83280286535070724090997011867420035036371825721190494225414289742055742984358896875472420318225230678293731663639602570716144240093473808), (51782, 138688330400410289073071129632570719732239792233701367190731263709625489143099081931780450820340465871456426513197850810330180332618720683, 170125742727044774910760531935063203055611060756603140507143203986262167293571724634013805155410600162365912686014770162062681198386288889), (47187, 10534802678442487837280616686883589271451368053383038784022423785448864590062853493144237915177882159884178833275707831212875059529194646, 44020922209649411611037297431396744781331549307004016436712204031388958263022764580623180006158370588404474001975809609981870329621189035), (20888, 34819763672902036157669859724068165798548667738961670929002026420848660836618623952466139911928122088329046453935949975143916564328664291, 6831021413636296238007748534698594530969163888534017546141535860754726822773237277419375571101341517322377015835258618545340026621521122), (14967, 13611103486405966842121606959724592908018436762780206711380792844698810563710728680868435173084514972140559114593320675118757801625160421, 99914972439163349188302038730811412898725512901078371078004950078165889249499801230915242512464551149442395138695813892739368491757101029), (21549, 104547499949343572207646280750715648799054113597529808336747962693692034171223429570702935084071224241474370671091656265304212191162293136, 166494098361947141388216189046517254276905596688417467604180761455380737062463112112335665081238706821806887557610312117173970926504608372), (40590, 166505815200647706998308766846870259326005689810911371376635033112103381423082474123094698181408686373172667639430974398827202540393326271, 170218699910803011799967318270505480642608850383236523646175494902436672472145707553870928044777041479926463944587106543369891603168820347), (43878, 111155007141557424434501002566354498120485546196211718669533885754067456832189747241566713536450822381546976059409393352095246251865410827, 105323772602317898995691778291099709043264219956628113235508902381812367503402390177310897202939755166001012108344867940836143972748747039), (38260, 14211293094533435192803128753107944304911171887929931558568748820011103696033465323453259720678589959797165348524113800322598185413661975, 24283801631526244407609626767089810597477682429372529731347201192931007691871100997787925981118889159621817146724066355553807553468114028), (41405, 7907327747983882873305572836701763195981337325384249479177365378195442423985571945826239934952969808283981583486507967363677494387011211, 15622225097878886219990259731420777584486753218607740055428528748215733831901476808353583898887156163929805348855161536443940654593602251), (14661, 51482108238809139290462006146851585257854469427268876063159881355786438631578520569199933821433517587726566875524868507662514235569470679, 44290632315049733657154794334167505050416606503625634362291427314509275910868430958507325327731866943468521261202199428594141810986858176), (6761, 124062543637890083534074636532886057611071555567351430978669732405728165818988321958204387396369009570009906520485595430902105672425574562, 113551844113960053847237053456609070961766413795282588845624564556326180601124869119445488814049080833843736702606999732933362475286874225), (59699, 135927586181727065834694503584694182678202685996628904223828912306751584280689061775266841350506490422990428119854557947341852729673523918, 16091839832275357152373597081365278413315144892546354880166343367809860390438461383982928776740654488170184650953178183662898361396257566), (58857, 89651910611707423828615441004662950541566177634302806479709120890824051570954649970257278238912869777315243626337931971363708172728572553, 13785156418114809338461328007021468706291413706174265738804043783338870051503253488918149840624141769889659813294803295030393547384006202), (31622, 135558868400469673333671562535293146859091818069848376181753301125829105179875660360236543135413011575593186229025828698201184331055106929, 131914509848637157487739844070887187259077386467343232082490727457650529166309775371658225592876562114108837450835205161345021460368719915), (36010, 168674261221455394002039146993178624558083552604317485844912836985672740426190124566291082871685098257270322462970871887163411175933364493, 88668717427849786331240302050317440891786056852980528674156470400764856831505712107163664396349069211044185267337640397803186924852276421), (22526, 19874072984760162617799160204510140736609967480737322950421709870591944290965686406551230390278061561162317098868248175325795523082741203, 98274433791761744178879721056036695316458004043487172274088076244943476571952663951526279064200544864026699236679197533261181813776716609), (10521, 113118485381642502482383880583618336040050455362863990554511885142679385066196768769638219580316450430036510431159954434707520397551284855, 37753017485879122204795484577106734379652799591516853990345738427995453302506156267110978462724152540722725047280561187384932494828181974), (5040, 144843671191916488001376680094163801355853342688498855480979784885421560726707424007155901862760171604952961865576055944507760535763128335, 108199058402255009140598542256305276190163878307878575483145759197344245691049414732578778078404985798352376940705149643777159137522606363), (64472, 104144280812416744793221288367610206496064158329153139516641754686837193962183418922873618124689690868346450827695696238596979969760825270, 80436764657349951542056736334494797410492756298506011937805342922831207403651210816578697005522571969913571537721404637434118158168867432), (47299, 135355373382545338514174936979736062146871225559407349919331414137160569255724868471615738219342033272666099317081581602465745207208889121, 27335953209917547948826168931104227601493358791768621354729203365245424823877201906871758021478892519035322475904865753953396393322125904), (44755, 153791268282179159058916909113156675268237909642067757040977696309237366545345724276610587889762384429135504446832315702501968661300696853, 165106690247855297939786596195640104276023389256310405045639412273443527364858076530315818452037217132470284051003622946803596954437054800), (57521, 36345811694372221220805514188422434381257774329900513423449070034861700921756207271651515493743575614821062023461020918002450920146878381, 87946923034904382613082941712274431152018817720996130695502431362897614867042164550755925643531618075905519452405252882426674655530538142), (64632, 140032283568053452635631388315873998556696257237841343790513511747903790607023436638795693549401597087076503718315302816769316815519781767, 48860998623736615106718527681190358444895376176649643663627775867108057949256777588005465463210994305706302029739114489875476124786980798)], true, 39762780328368694739673678873937711630721347143747976547556952417453757312975074320465646884954741472252209564788729844211981320779569699⟩, ⟨541203384023, 1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550, [(240, 92551063237202497066118482637211077846162633854670960300521881294111050552526139721273902145804215741552051159588708852747799809076160001, 53434381273784938611084314446717319203058084891050447935890083199268755699276437630011411199186853962760366520953399988621925247191591200), (35653, 64427713371389948283921248168361065476046273643843881295404941044586501617670486078798735834038884257381174802583694644263662676673676494, 49322202169702446659623811044644021063287147012239134482575900483898789835343933432947639075493344034864852053444614176142090598572793226), (57671, 116547757844989236083870286503188281268974420373241116265946535262200036675988443073873228993741571998580240457232339889914954536723626286, 112380500918019635613945118486698882502368002917296093914212148562181820565272765155093603184100338974661491483231185019416720444606491416), (62506, 12110552770888383101861654614629897645277591458274791174053424485685356654027544760438406624159810020657074119406159941931924644775543447, 151969682224566966547184947361152584272068944390352849917409507809972025431334235784839357857234483228156064351659536103833776491892035031), (2895, 155182649189949145756105089622533015960328480201067046406921898092203080554610255779488976040119022525811643952613871942669768364418055933, 143166146222566790724427884436501340573286945826584770517642307201501860440338397713868259132613989725220139353567493159842360864592400736), (835, 84584098439778243801082548346104784997188228026661461484320861560882421456511817499086074897258216179019942671338058050161717798218923459, 76073011665415438561400013867592698866248043439460767481965154282704229794113727703531959647178703971924377394080826961512190789700680439), (8980, 55423725891098974136033562644340481495563060265934216390593836718860059628932553934909822601640486999659938157511616940089086083930748324, 83535950563942214817879150873936761154567802260418224661862386699923979778727825828846874319470793247931612778551375133771074191149611545), (37007, 170253379569088683364570065914281692912058929149028727156809950100722650000708180441407544289208346479118256967881057864633848092309121771, 2852053236061940927113784628688821357937132420233850766409001653671004806000791252014652860502345339914158945692615124639045727922311895), (36276, 167926388388155975396767023974805220747264893547272049926376183020430320703876082008469889802423548170233225724619117262233047164617197669, 147931813283456704084835763493776817148419449720140501477638721834388279241906320898058363180578519244851974235861612973816041721803247722), (34547, 120681022273862091885661536471440274454451894762033853919044197063199548836526889115880125918632134526066492564683276441887599813209013860, 68665993002532071507170313832008732315539397426723974948530541598618197430146257499814341174230242209524065702405744178248463662394496059), (41448, 27558932843685494543694349815807484518578174394395218694745397442746299695083904350790993421444168395275308591180118920995696379143389322, 81767887419625751992385071990998954928643196708993769970111460114578823784134784136394483712552789530951607776828457024623372943351025798), (4287, 24132249005792451604736473541902023092502169852449576336265419676968337493876484504324342192395241217553600397813712637585415451385197971, 49588374251779850086713547059815425337837422618360302702835091143088394502400320440230927864050984700410297476721508031880335815052592881), (20144, 7304245909465837067130277922507319922604119135909818431544471167924732928534225870245746772763700840540478915376787951388832190596338986, 98494344403715159993181185437652760129881921173120079267622957221622248533556093886890712178918193142162470967714781177984468037035567479), (63148, 85054344621572327596525383404868735406395487533849452491134741759637043875722358959742479621482251712837375723845406376773548687735039359, 45120192406819752886193610881945534206193747201723539008803735922509100889626637600165634301905899469801565746199459333537911304379683908), (10469, 33018296790430777468071240058418653870644811955705532789421956854160176609426455130933057390778520306113290672003807153709602759169448880, 169140225738237619310625569818063794809504414786227875702220593710281845587863254537458408481782774702973916310976806137814939928323298131), (29325, 130011788765085687818195718310488682223758930430343261285502965603875177258040131920125975091825150501865496576207423054901225478491227657, 117365081004259287810550092417873039360256440809487349439724890903966420703365055680037648856220096508636639942864945439955229116505737095), (28179, 31936396466087515259305180090977771589238270891780673496498582467916680060094207702528992055554205800263428347578885831995946595772568212, 130148015304819861347449024686679942567462729979517450010337269292878823583781161808549439473123534890152814576507757777351406717892109285), (37681, 59536882960820567480749557590298020662454495209183902550866598689495937829429842803595668028583779655575872186886340908056594485542529090, 64519726305738357268496166581574493666660794649617318235138430601138987844444792034717951524128617182315497476565556872335750298766875696), (54811, 54168003743245572237346381886112028191730714726635879945977835858461418002506114890905674031344065854982079744550063000947678569252773084, 141291027086792052761747189973959291237534962483895608245979679073541572573565621442616260376764281592332687313265132823874378320552753322), (32175, 163044926584938983011216474180964086152175576168962348622251359311343461054306004979190995826150034094319319144271407376985234785580242672, 150297975692907271933805116102871836608025897301591227178686507416754705290539217207353643618916252371811349067105259390258891550539651791), (22968, 123411103574479498231072282474219978394703790402661146635736138911353645275580102505342826516892098054837178201155220275650238255367658785, 169896906563832035076948123590346260730571433242883961883635879977435815764199117388254734106752854691493082209256457680698821828164911597), (57323, 58462699260579758463878549629361012270622524238991842727639988984088087477076996335758188853578691943569831437511600239393743989141002554, 143515912385236078980000920858445211837635077563719749425487224098281354981834624683078181601892528301115790019599415134691239530893406796), (10178, 125152836165134120315911434776748837167990986936216281243424289815676640697229074667732079344230669306600629781941438068744999576033132319, 125691422459014664809721165503283344716777087722992243391805582018880261466173500144465913016497565271609817736840101109641895733702094964), (14888, 58248784340188607483387326634419696885272467483960787694173597839189679190099095771423336212283052809785097075006913886828938043889472605, 172398127162130941974216011893073206260338874252472461979082802341862343680457715668959180196237949406113750630826037392919983937042531683), (850, 167173141024848939883470823443399059582859433624951733321061269239426774522507944128037855926815875363037455870571982508376078063034384118, 94631243459553396543336134979180918835108465444021505712004983281239879662918027890644449499573153509833385844660707112311242607574413528), (26874, 100938495598347785281892461762932963731934272348778784834556875558845958618567236067299628200277237909972732551676211725215652274793442009, 103500557654688898702161991127054545299632406119771222383546180751244676511755811067274359839916224297631638522239094091146893686120385408), (44776, 85603922820808733568288398194761585209675259233110721872026215901047213321214638657943994816291301376641866869116761722682095635846659131, 30221257119564321047784706452232363720881116454146921975901590242999413329075912475669677466091078883555451452241153153337054809066738684), (10077, 160612154890034680313474474604991354165410251233797146288412719045217236777389824879364773753582423046764145061766869595851192455864280457, 94416785668144718195930146602749408269492302274047324781465245537196330209345270513584965065052156925330357438316206983084552911926399004), (60136, 1, 0)], 66629774113904737548905911705980367259667871608006197422786833063375608679006600168860689380391495017600208329379701836409602690999873805, 26623845645011044786981504502794091796645336417778135683687974449168538456269030526487542474062820079042535566985541103144412861417490481, [(1, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240549, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240550), (59568, 4840731405170824976551375732303431696524325477254476301293636547461671542162635281586223249273424213733631339342425572448646798419858379, 130734297435559022378549547257672655275489610680918774232301473387228478916301083596234178705262962249084461773616587522030064161529059190), (50677, 115331315277819004222084563075557805598488036712232235888678595737735059477409788503475522929899112683671369502885040942827605805084164553, 136480725713559264545674058160198475197056853045111875856179071790801668987937744967506931530260557037432483242909318412777504951429933444), (64950, 164717724816474810117603908638612514047008050113110179315303922385870715471522609838788246807091169370635549378930524678854971096734676208, 62540770060085547056316264919545042057901843443025745177441325831142620487416177091268981289262790309177018824541153622229418724573967819), (47660, 47666096167675314115059105761532744597934659055869987134789670926944943753310590686673223341187909866558245890544729265897916459362843341, 164774819806689109127514380935746683028054699076944206424858142347869284786231841892736147079589675258717605441803128838312565331346135849), (53564, 114559355613862816234953636937270750217670500779098985198401040616656021941202176483366667300181017108045304025836862824546968480958378284, 135645124849902579591742808946879323755371838142166721546310907060576617655028213831048589714756959973591738989945765205627586796755015677), (29653, 84611962673515895821103740378025704995059431683679054021874052814958035411677726839736066380975506108677447272004260764827991794450852083, 40018954816975078725233151368909809745859876313605600695352285327896626487380417988289447773462281704977035968768237537594929335665221666), (42385, 125593811677893720348744453321097329737025663946710155746769077329957090565709559261208515325930814186503061255918555995250324470220405436, 42971240157925692418967321253162222590854883546424482541689716385630965372055013681908927807092771731319974470553723235474800423710443642), (50924, 45138348049601707186674784903854494328746201590270195361602951314936315476972855474685504891065873833959334578280747662914283811044882739, 113054701029953115317948791082776879811517968549479754594228149405516364664716909726262309108540982491102791176935506237076596924663160535), (16719, 104223005837334000698624458631164130876414371157169955906877512461878672204813922697730815543481120387339214066072191132211866492246997611, 51912753466521326957959057444935866642268752146572605951536681556272517911945387822567477968741048453590322831221031144049206201844738322), (48391, 30130541192130339689419770043343665492671026827614884941796438544346266131106243712632244017529106189864914649238839242332593257024509736, 8001949655141007560811919225116927163391884431895846194535489457404618986684658634933354547244250901082503949321492017643614797577746143), (2627, 89059621134575951388421171479552679383246934161991843374691445874965019640662624924496419073697351664178447740540415391100505178957506998, 38211995220188260390691081728188433437356865614855573619882835854776291160642541828223803435540699946994828160265084303059728864049718719), (51333, 26441065647511343498864724636977826913988153979165679902890704099937489049117066261366728730043658938120780568790852396506697230324201392, 42400961628927587631361613316934070364929529593391373625191026550894382084628049546868470171670841726196564203192448218600153457627423613), (7683, 155220181416693919642736337027148933240989465267573607714921066076551226229169295526070030685228697244367810655528370137102174029005608833, 152534601717719051971334513093482533243062318897248961113880350666789584710921915040442205199054566353816461930295553433096847022173819695), (674, 104746428926020958797944143298933430992390049903154943548811306242574141320507653853719525742535076434763762772740077989869870496571471870, 117187119741206885870695174938358335584754913325077980332729690616065496468816772197511991610513550909240359447470996395548796097683486231), (57489, 4484699109429258294165425214521189548236871978229472236174492286520816050819561496745597572017495761174611985501808528058720743919869140, 65861426786007501514398886011051938777339895035775135777802519596365052037699621956237892114823650415174107555225979352810237699092468208), (995, 137840021577905263143176729868599340706306230851158149656324980993859960192330038983296433101728958305514731693800609408542694941378521751, 37810988605187350615909463860851596207228111507835879343723619772759413130127042854710003328217349532467605978159431118080824728275766615), (18014, 59074583274605926240000709563214777653847600824106895480030585166786202068001965318740246800308186192231559497367346864697877129897026130, 37121667561314160701520802067895098463594505138633599600027299680027842348787662207656754031620489010254212547036099142675288267542571770), (34429, 125146689029746971099753267480240925721596522977573150455980668914518846480115127116655433427189021409028673023094655009667250848405047526, 25802457972599754265002705632348199644010492792810391632531011814605159186456868869181188360371598332366687760727622618934519775170253348), (34870, 1181828326653512051464512969830864076135823497453614947491803743872605534536718046281790628310757947643910022989453779679019276263440043, 132804805776603176141586415311718278134548386671368337361179100965180371665759002670626017620751583447539915431225816333824873082202148565), (61229, 64699878905033967648803912039203503111721394358188003543927714491085770488058370981544841108377798643071467833235675546120031461710014746, 17417070346197081474084131107263341394222522049154615916428399379331863308603562323653846439343759562959912167967285610748444763798237847), (20827, 166723049336386766700836052707568634221186450927201705731020446172813609821009387337876247491485089187416105259171146111124199851700897558, 169555517054205069102076642311381510137788044478967664468665614666833799478605446829534664315077549186098229722023637113519476602187736195), (44786, 79013023549199641012942837311144087618459177403730202451614428856414849123933231463686955195818725774273988117856846792156671251082256183, 130822291284172550273688001292460285671586169225717223295540409185742103667432500165868885501196424697147887641599530213693364288366170644), (64978, 93250837316193822020915735464111581400112502222577473693464477732432503250808196249736368075071252961177361623389766356127317617925480235, 174592930931151929623406805577380382670579404343282251048676506868206676163343511237499250107256585758714316523079128412800165919805946218), (3385, 45670115892690970653018621518278697677610194822940128207888145696730036112692535723702363579354184297026127794548029453403942474450138653, 43397188044110863993759551425842468520058114184879681491013473425280535246631748758284615813809063056147968470818019469561152102852247338), (60465, 82842589473349253343265692194334210833003376651207611757377609362599596123230723140012979107338268338694285478957583087020480056502630306, 136433236710626123013369520346234308461133490721589777474631261174589188538235981595723656768703818536381202302326469601530761100641473794), (55128, 66629774113904737548905911705980367259667871608006197422786833063375608679006600168860689380391495017600208329379701836409602690999873805, 26623845645011044786981504502794091796645336417778135683687974449168538456269030526487542474062820079042535566985541103144412861417490481)], true, 17366179351690892274643541503611214279737176205661410450913846730893737208694357854081624445570613487619822272110470224621061161313619428⟩] rfl (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact pr_0; rcases List.mem_cons.mp hx with rfl | hx; exact pr_14; rcases List.mem_cons.mp hx with rfl | hx; exact pr_61; rcases List.mem_cons.mp hx with rfl | hx; exact pr_133; rcases List.mem_cons.mp hx with rfl | hx; exact pr_146; rw [List.mem_singleton.mp hx]; exact pr_176) rfl
    (Or.inr ⟨lt_of_nblt rfl, rfl, rfl, (Or.inr (ne_of_nbeq_false rfl))⟩)

-- ### 7. Witnesses for `2 ≤ n ≤ 100`

private lemma case_2 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 2 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 2) (b := 2) (P := 3) (by omega) (by omega) [(1, 1), (2, 3)] rfl rfl pr_1
private lemma case_3 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 3 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 3) (b := 2) (P := 7) (by omega) (by omega) [(1, 1), (3, 7)] rfl rfl pr_3
private lemma case_4 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 4 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 4) (b := 2) (P := 5) (by omega) (by omega) [(1, 1), (2, 3), (4, 5)] rfl rfl pr_2
private lemma case_5 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 5 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 5) (b := 2) (P := 31) (by omega) (by omega) [(1, 1), (5, 31)] rfl rfl pr_10
private lemma case_6 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 6 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 6) (b := 2) (P := 3) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (6, 3)] rfl rfl pr_1
private lemma case_7 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 7 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 7) (b := 2) (P := 127) (by omega) (by omega) [(1, 1), (7, 127)] rfl rfl pr_26
private lemma case_8 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 8 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 8) (b := 2) (P := 17) (by omega) (by omega) [(1, 1), (2, 3), (4, 5), (8, 17)] rfl rfl pr_6
private lemma case_9 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 9 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 9) (b := 2) (P := 73) (by omega) (by omega) [(1, 1), (3, 7), (9, 73)] rfl rfl pr_19
private lemma case_10 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 10 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 10) (b := 2) (P := 11) (by omega) (by omega) [(1, 1), (2, 3), (5, 31), (10, 11)] rfl rfl pr_4
private lemma case_11 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 11 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 11) (b := 6) (P := 313968931) (by omega) (by omega) [(1, 1), (11, 313968931)] rfl rfl pr_150
private lemma case_12 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 12 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 12) (b := 2) (P := 13) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (4, 5), (6, 3), (12, 13)] rfl rfl pr_5
private lemma case_13 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 13 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 13) (b := 2) (P := 8191) (by omega) (by omega) [(1, 1), (13, 8191)] rfl rfl pr_74
private lemma case_14 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 14 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 14) (b := 2) (P := 43) (by omega) (by omega) [(1, 1), (2, 3), (7, 127), (14, 43)] rfl rfl pr_13
private lemma case_15 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 15 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 15) (b := 2) (P := 151) (by omega) (by omega) [(1, 1), (3, 7), (5, 31), (15, 151)] rfl rfl pr_29
private lemma case_16 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 16 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 16) (b := 2) (P := 257) (by omega) (by omega) [(1, 1), (2, 3), (4, 5), (8, 17), (16, 257)] rfl rfl pr_34
private lemma case_17 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 17 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 17) (b := 2) (P := 131071) (by omega) (by omega) [(1, 1), (17, 131071)] rfl rfl pr_96
private lemma case_18 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 18 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 18) (b := 3) (P := 577) (by omega) (by omega) [(1, 1), (2, 5), (3, 19), (6, 7), (9, 1009), (18, 577)] rfl rfl pr_43
private lemma case_19 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 19 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 19) (b := 2) (P := 524287) (by omega) (by omega) [(1, 1), (19, 524287)] rfl rfl pr_109
private lemma case_20 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 20 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 20) (b := 3) (P := 4621) (by omega) (by omega) [(1, 1), (2, 5), (4, 13), (5, 211), (10, 55), (20, 4621)] rfl rfl pr_69
private lemma case_21 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 21 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 21) (b := 4) (P := 8352709) (by omega) (by omega) [(1, 1), (3, 37), (7, 14197), (21, 8352709)] rfl rfl pr_128
private lemma case_22 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 22 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 22) (b := 2) (P := 683) (by omega) (by omega) [(1, 1), (2, 3), (11, 2047), (22, 683)] rfl rfl pr_44
private lemma case_23 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 23 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 23) (b := 6) (P := 777809294098524691) (by omega) (by omega) [(1, 1), (23, 777809294098524691)] rfl rfl pr_201
private lemma case_24 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 24 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 24) (b := 2) (P := 241) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (4, 5), (6, 3), (8, 17), (12, 13), (24, 241)] rfl rfl pr_33
private lemma case_25 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 25 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 25) (b := 4) (P := 1440528320401) (by omega) (by omega) [(1, 1), (5, 781), (25, 1440528320401)] rfl rfl pr_179
private lemma case_26 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 26 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 26) (b := 2) (P := 2731) (by omega) (by omega) [(1, 1), (2, 3), (13, 8191), (26, 2731)] rfl rfl pr_63
private lemma case_27 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 27 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 27) (b := 2) (P := 262657) (by omega) (by omega) [(1, 1), (3, 7), (9, 73), (27, 262657)] rfl rfl pr_105
private lemma case_28 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 28 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 28) (b := 3) (P := 369181) (by omega) (by omega) [(1, 1), (2, 5), (4, 13), (7, 2059), (14, 463), (28, 369181)] rfl rfl pr_107
private lemma case_29 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 29 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 29) (b := 3) (P := 68629840493971) (by omega) (by omega) [(1, 1), (29, 68629840493971)] rfl rfl pr_189
private lemma case_30 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 30 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 30) (b := 2) (P := 331) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (5, 31), (6, 3), (10, 11), (15, 151), (30, 331)] rfl rfl pr_38
private lemma case_31 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 31 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 31) (b := 2) (P := 2147483647) (by omega) (by omega) [(1, 1), (31, 2147483647)] rfl rfl pr_156
private lemma case_32 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 32 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 32) (b := 2) (P := 65537) (by omega) (by omega) [(1, 1), (2, 3), (4, 5), (8, 17), (16, 257), (32, 65537)] rfl rfl pr_91
private lemma case_33 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 33 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 33) (b := 2) (P := 599479) (by omega) (by omega) [(1, 1), (3, 7), (11, 2047), (33, 599479)] rfl rfl pr_110
private lemma case_34 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 34 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 34) (b := 2) (P := 43691) (by omega) (by omega) [(1, 1), (2, 3), (17, 131071), (34, 43691)] rfl rfl pr_85
private lemma case_35 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 35 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 35) (b := 4) (P := 106471574188981) (by omega) (by omega) [(1, 1), (5, 781), (7, 14197), (35, 106471574188981)] rfl rfl pr_190
private lemma case_36 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 36 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 36) (b := 5) (P := 196917841) (by omega) (by omega) [(1, 1), (2, 9), (3, 61), (4, 41), (6, 21), (9, 27721), (12, 481), (18, 11721), (36, 196917841)] rfl rfl pr_145
private lemma case_37 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 37 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 37) (b := 40) (P := 114867606414015793728780533209145917205659365404867510184121) (by omega) (by omega) [(1, 1), (37, 114867606414015793728780533209145917205659365404867510184121)] rfl rfl pr_241
private lemma case_38 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 38 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 38) (b := 2) (P := 174763) (by omega) (by omega) [(1, 1), (2, 3), (19, 524287), (38, 174763)] rfl rfl pr_100
private lemma case_39 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 39 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 39) (b := 3) (P := 134473349011) (by omega) (by omega) [(1, 1), (3, 19), (13, 1586131), (39, 134473349011)] rfl rfl pr_170
private lemma case_40 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 40 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 40) (b := 2) (P := 61681) (by omega) (by omega) [(1, 1), (2, 3), (4, 5), (5, 31), (8, 17), (10, 11), (20, 205), (40, 61681)] rfl rfl pr_89
private lemma case_41 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 41 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 41) (b := 7) (P := 44487435359130133495783012898708551) (by omega) (by omega) [(1, 1), (41, 44487435359130133495783012898708551)] rfl rfl pr_223
private lemma case_42 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 42 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 42) (b := 2) (P := 5419) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (6, 3), (7, 127), (14, 43), (21, 2359), (42, 5419)] rfl rfl pr_71
private lemma case_43 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 43 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 43) (b := 5) (P := 1136791005963704961126617632861) (by omega) (by omega) [(1, 1), (43, 1136791005963704961126617632861)] rfl rfl pr_219
private lemma case_44 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 44 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 44) (b := 3) (P := 2414250301) (by omega) (by omega) [(1, 1), (2, 5), (4, 13), (11, 175099), (22, 35839), (44, 2414250301)] rfl rfl pr_157
private lemma case_45 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 45 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 45) (b := 3) (P := 204521695561) (by omega) (by omega) [(1, 1), (3, 19), (5, 211), (9, 1009), (15, 3571), (45, 204521695561)] rfl rfl pr_173
private lemma case_46 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 46 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 46) (b := 2) (P := 2796203) (by omega) (by omega) [(1, 1), (2, 3), (23, 8388607), (46, 2796203)] rfl rfl pr_125
private lemma case_47 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 47 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 47) (b := 13) (P := 22137406298265966315641393147750228275603823278911109) (by omega) (by omega) [(1, 1), (47, 22137406298265966315641393147750228275603823278911109)] rfl rfl pr_237
private lemma case_48 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 48 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 48) (b := 3) (P := 41432641) (by omega) (by omega) [(1, 1), (2, 5), (3, 19), (4, 13), (6, 7), (8, 97), (12, 61), (16, 6817), (24, 5521), (48, 41432641)] rfl rfl pr_140
private lemma case_49 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 49 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 49) (b := 2) (P := 4432676798593) (by omega) (by omega) [(1, 1), (7, 127), (49, 4432676798593)] rfl rfl pr_183
private lemma case_50 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 50 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 50) (b := 14) (P := 57259083067102682911601) (by omega) (by omega) [(1, 1), (2, 27), (5, 166531), (10, 33671), (25, 227839776323816925668401), (50, 57259083067102682911601)] rfl rfl pr_209
private lemma case_51 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 51 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 51) (b := 4) (P := 8037383607237646741) (by omega) (by omega) [(1, 1), (3, 37), (17, 17050729021), (51, 8037383607237646741)] rfl rfl pr_203
private lemma case_52 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 52 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 52) (b := 22) (P := 112262966836983595934123293523053) (by omega) (by omega) [(1, 1), (2, 43), (4, 925), (13, 128337680143963291), (26, 10169358967958191), (52, 112262966836983595934123293523053)] rfl rfl pr_221
private lemma case_53 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 53 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 53) (b := 3) (P := 19383245658672820642055731) (by omega) (by omega) [(1, 1), (53, 19383245658672820642055731)] rfl rfl pr_212
private lemma case_54 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 54 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 54) (b := 3) (P := 377604937) (by omega) (by omega) [(1, 1), (2, 5), (3, 19), (6, 7), (9, 1009), (18, 577), (27, 397760329), (54, 377604937)] rfl rfl pr_151
private lemma case_55 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 55 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 55) (b := 13) (P := 142133298618336378740831753973647476840304101) (by omega) (by omega) [(1, 1), (5, 122461), (11, 1049152023349), (55, 142133298618336378740831753973647476840304101)] rfl rfl pr_231
private lemma case_56 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 56 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 56) (b := 2) (P := 15790321) (by omega) (by omega) [(1, 1), (2, 3), (4, 5), (7, 127), (8, 17), (14, 43), (28, 3277), (56, 15790321)] rfl rfl pr_134
private lemma case_57 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 57 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 57) (b := 34) (P := 8812983841405941219468590980145032854004986416334996439) (by omega) (by omega) [(1, 1), (3, 3367), (19, 54259954975536639405147083167), (57, 8812983841405941219468590980145032854004986416334996439)] rfl rfl pr_238
private lemma case_58 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 58 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 58) (b := 5) (P := 20728082811027490541) (by omega) (by omega) [(1, 1), (2, 9), (29, 185976284546943991381), (58, 20728082811027490541)] rfl rfl pr_206
private lemma case_59 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 59 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 59) (b := 3) (P := 14130386091162273752461387579) (by omega) (by omega) [(1, 1), (59, 14130386091162273752461387579)] rfl rfl pr_218
private lemma case_60 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 60 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 60) (b := 5) (P := 179265994321) (by omega) (by omega) [(1, 1), (2, 9), (3, 61), (4, 41), (5, 2101), (6, 21), (10, 461), (12, 481), (15, 229741), (20, 263761), (30, 362581), (60, 179265994321)] rfl rfl pr_172
private lemma case_61 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 61 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 61) (b := 2) (P := 2305843009213693951) (by omega) (by omega) [(1, 1), (61, 2305843009213693951)] rfl rfl pr_202
private lemma case_62 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 62 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 62) (b := 2) (P := 715827883) (by omega) (by omega) [(1, 1), (2, 3), (31, 2147483647), (62, 715827883)] rfl rfl pr_154
private lemma case_63 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 63 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 63) (b := 34) (P := 8991708222394321573627001620174283236263672596382073849) (by omega) (by omega) [(1, 1), (3, 3367), (7, 9904907167), (9, 4248740233), (21, 2023610749986959959), (63, 8991708222394321573627001620174283236263672596382073849)] rfl rfl pr_239
private lemma case_64 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 64 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 64) (b := 9) (P := 3512911982806776822251393039617) (by omega) (by omega) [(1, 1), (2, 17), (4, 145), (8, 10657), (16, 59823937), (32, 2134495165562497), (64, 3512911982806776822251393039617)] rfl rfl pr_220
private lemma case_65 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 65 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 65) (b := 2) (P := 145295143558111) (by omega) (by omega) [(1, 1), (5, 31), (13, 8191), (65, 145295143558111)] rfl rfl pr_191
private lemma case_66 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 66 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 66) (b := 17) (P := 3227583554592234525864529) (by omega) (by omega) [(1, 1), (2, 33), (3, 817), (6, 273), (11, 16679710263217), (22, 1571638859153), (33, 2554425290429996364549169), (66, 3227583554592234525864529)] rfl rfl pr_211
private lemma case_67 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 67 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 67) (b := 7) (P := 418364165757172442919546303805118823151668308251259902807) (by omega) (by omega) [(1, 1), (67, 418364165757172442919546303805118823151668308251259902807)] rfl rfl pr_240
private lemma case_68 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 68 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 68) (b := 3) (P := 1282861452271981) (by omega) (by omega) [(1, 1), (2, 5), (4, 13), (17, 129009091), (34, 25854247), (68, 1282861452271981)] rfl rfl pr_193
private lemma case_69 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 69 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 69) (b := 2) (P := 10052678938039) (by omega) (by omega) [(1, 1), (3, 7), (23, 8388607), (69, 10052678938039)] rfl rfl pr_184
private lemma case_70 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 70 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 70) (b := 3) (P := 392943879511) (by omega) (by omega) [(1, 1), (2, 5), (5, 211), (7, 2059), (10, 55), (14, 463), (35, 115160837611), (70, 392943879511)] rfl rfl pr_174
private lemma case_71 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 71 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 71) (b := 18) (P := 130851280453037064756317028872918995935731868404502382444554756621930025436662224870381199) (by omega) (by omega) [(1, 1), (71, 130851280453037064756317028872918995935731868404502382444554756621930025436662224870381199)] rfl rfl pr_249
private lemma case_72 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 72 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 72) (b := 9) (P := 65080399597976812271041) (by omega) (by omega) [(1, 1), (2, 17), (3, 217), (4, 145), (6, 73), (8, 10657), (9, 1166833), (12, 5473), (18, 420337), (24, 32950081), (36, 211834943713), (72, 65080399597976812271041)] rfl rfl pr_210
private lemma case_73 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 73 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 73) (b := 47) (P := 91588019915633166327821690138276466521280222166861730175848250090666510342315068733846348990364669227925344611954091714991) (by omega) (by omega) [(1, 1), (73, 91588019915633166327821690138276466521280222166861730175848250090666510342315068733846348990364669227925344611954091714991)] rfl rfl pr_254
private lemma case_74 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 74 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 74) (b := 4) (P := 2698559459340638836021) (by omega) (by omega) [(1, 1), (2, 7), (37, 18889015647572689857421), (74, 2698559459340638836021)] rfl rfl pr_208
private lemma case_75 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 75 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 75) (b := 20) (P := 6276482038188522836005459181734410187865751801271201) (by omega) (by omega) [(1, 1), (3, 1141), (5, 723901), (15, 21292360261), (25, 334946110465027552750155601), (75, 6276482038188522836005459181734410187865751801271201)] rfl rfl pr_236
private lemma case_76 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 76 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 76) (b := 3) (P := 103911691734684541) (by omega) (by omega) [(1, 1), (2, 5), (4, 13), (19, 1161737179), (38, 232557151), (76, 103911691734684541)] rfl rfl pr_197
private lemma case_77 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 77 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 77) (b := 2) (P := 581283643249112959) (by omega) (by omega) [(1, 1), (7, 127), (11, 2047), (77, 581283643249112959)] rfl rfl pr_198
private lemma case_78 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 78 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 78) (b := 2) (P := 22366891) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (6, 3), (13, 8191), (26, 2731), (39, 9588151), (78, 22366891)] rfl rfl pr_136
private lemma case_79 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 79 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 79) (b := 8) (P := 220850092209355591999793321040563526382178219220559368038951319096656329) (by omega) (by omega) [(1, 1), (79, 220850092209355591999793321040563526382178219220559368038951319096656329)] rfl rfl pr_245
private lemma case_80 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 80 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 80) (b := 2) (P := 4278255361) (by omega) (by omega) [(1, 1), (2, 3), (4, 5), (5, 31), (8, 17), (10, 11), (16, 257), (20, 205), (40, 61681), (80, 4278255361)] rfl rfl pr_161
private lemma case_81 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 81 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 81) (b := 4) (P := 324655982360131189201878297940633) (by omega) (by omega) [(1, 1), (3, 37), (9, 6553), (27, 74266677577), (81, 324655982360131189201878297940633)] rfl rfl pr_222
private lemma case_82 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 82 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 82) (b := 17) (P := 9217867695532213598164653679560528994154523814001) (by omega) (by omega) [(1, 1), (2, 33), (41, 257421581557974155356915656778576400178109444486801), (82, 9217867695532213598164653679560528994154523814001)] rfl rfl pr_233
private lemma case_83 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 83 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 83) (b := 6) (P := 38597010273382026865943479201909913542774057395694590257401367491) (by omega) (by omega) [(1, 1), (83, 38597010273382026865943479201909913542774057395694590257401367491)] rfl rfl pr_243
private lemma case_84 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 84 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 84) (b := 14) (P := 2812970053502758433657564101) (by omega) (by omega) [(1, 1), (2, 27), (3, 547), (4, 365), (6, 183), (7, 42664987), (12, 33853), (14, 6228223), (21, 39604980363859), (28, 41231186880157), (42, 46092033680239), (84, 2812970053502758433657564101)] rfl rfl pr_217
private lemma case_85 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 85 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 85) (b := 2) (P := 9520972806333758431) (by omega) (by omega) [(1, 1), (5, 31), (17, 131071), (85, 9520972806333758431)] rfl rfl pr_204
private lemma case_86 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 86 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 86) (b := 2) (P := 2932031007403) (by omega) (by omega) [(1, 1), (2, 3), (43, 8796093022207), (86, 2932031007403)] rfl rfl pr_181
private lemma case_87 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 87 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 87) (b := 80) (P := 27485854029485722668610360255339620836420929206066841720026923609117463381530413042814811499084686101787601) (by omega) (by omega) [(1, 1), (3, 18961), (29, 4729764414590630797848165743204957904012349083868708081), (87, 27485854029485722668610360255339620836420929206066841720026923609117463381530413042814811499084686101787601)] rfl rfl pr_252
private lemma case_88 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 88 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 88) (b := 18) (P := 97826691280555978743982752616179477865483404255601) (by omega) (by omega) [(1, 1), (2, 35), (4, 613), (8, 188497), (11, 29996513771599), (22, 2815437325339), (44, 8654145857477125265076301), (88, 97826691280555978743982752616179477865483404255601)] rfl rfl pr_235
private lemma case_89 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 89 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 89) (b := 2) (P := 618970019642690137449562111) (by omega) (by omega) [(1, 1), (89, 618970019642690137449562111)] rfl rfl pr_215
private lemma case_90 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 90 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 90) (b := 2) (P := 18837001) (by omega) (by omega) [(1, 1), (2, 3), (3, 7), (5, 31), (6, 3), (9, 73), (10, 11), (15, 151), (18, 57), (30, 331), (45, 14709241), (90, 18837001)] rfl rfl pr_135
private lemma case_91 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 91 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 91) (b := 4) (P := 6590599572364310754708781174055787590785141) (by omega) (by omega) [(1, 1), (7, 14197), (13, 65514541), (91, 6590599572364310754708781174055787590785141)] rfl rfl pr_230
private lemma case_92 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 92 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 92) (b := 4) (P := 198070760803185630083903713) (by omega) (by omega) [(1, 1), (2, 7), (4, 25), (23, 70274600998837), (46, 10066126765213), (92, 198070760803185630083903713)] rfl rfl pr_214
private lemma case_93 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 93 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 93) (b := 2) (P := 658812288653553079) (by omega) (by omega) [(1, 1), (3, 7), (31, 2147483647), (93, 658812288653553079)] rfl rfl pr_199
private lemma case_94 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 94 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 94) (b := 12) (P := 23281107599963914158092134715810592289776661639573) (by omega) (by omega) [(1, 1), (2, 23), (47, 517825977747375087017536604701005257535038703963037), (94, 23281107599963914158092134715810592289776661639573)] rfl rfl pr_234
private lemma case_95 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 95 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 95) (b := 34) (P := 85196635564480502844708159712425968978086789589623569005096732777758827146665869628746732762306236810203811071) (by omega) (by omega) [(1, 1), (5, 6300031), (19, 54259954975536639405147083167), (95, 85196635564480502844708159712425968978086789589623569005096732777758827146665869628746732762306236810203811071)] rfl rfl pr_253
private lemma case_96 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 96 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 96) (b := 4) (P := 18263712835003367041) (by omega) (by omega) [(1, 1), (2, 7), (3, 37), (4, 25), (6, 13), (8, 337), (12, 193), (16, 72097), (24, 51361), (32, 4338014017), (48, 3908032321), (96, 18263712835003367041)] rfl rfl pr_205
private lemma case_97 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 97 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 97) (b := 26) (P := 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240551) (by omega) (by omega) [(1, 1), (97, 174836719561207264287762220290379675156178701331776945090696781463427851076901470634592241122809368577077677652689940045545545284949240551)] rfl rfl pr_256
private lemma case_98 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 98 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 98) (b := 2) (P := 4363953127297) (by omega) (by omega) [(1, 1), (2, 3), (7, 127), (14, 43), (49, 4432676798593), (98, 4363953127297)] rfl rfl pr_182
private lemma case_99 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 99 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 99) (b := 175) (P := 325640236535626135170596830706916552990832952057258439674097668980234722188276523381350265174399270081117403386994435202018804983227001) (by omega) (by omega) [(1, 1), (3, 91351), (9, 84708293380201), (11, 288005300158479920119951), (33, 686188253845351897626809108335379191112108551), (99, 325640236535626135170596830706916552990832952057258439674097668980234722188276523381350265174399270081117403386994435202018804983227001)] rfl rfl pr_255
private lemma case_100 : ∃ b : ℕ, 2 ≤ b ∧ Prime (OMA.S_oeis_a250201.homCyclotomic 100 b (b - 1 : ℕ)) :=
  witness_of_cert (n := 100) (b := 11) (P := 329436107885151445793405522810959204658401) (by omega) (by omega) [(1, 1), (2, 21), (4, 221), (5, 61051), (10, 12431), (20, 162612781), (25, 1610900057884125109201), (50, 453348424000994909201), (100, 329436107885151445793405522810959204658401)] rfl rfl pr_229

private lemma main_proof : OMA.R_oeis_a250201_R1.H1 := by
  intro n hn2 hn100
  interval_cases n
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100

end A250201H1Proof

theorem OMA.solution : OMA.R_oeis_a250201_R1.H1 :=
  A250201H1Proof.main_proof
