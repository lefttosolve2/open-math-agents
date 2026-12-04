import OMAStatements.S_mo_397393
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-397393`: Non-polynomiality of `|{A ∈ SL₂(K) | A³ = 1}|`

For any finite field `K` of characteristic `≠ 3` and cardinality `q = |K|`:

1. Using the `2 × 2` Cayley–Hamilton identity `A² = (tr A) • A - I` in `SL₂(K)`, we obtain
   `A³ - I = (tr A + 1) • ((tr A - 1) • A - I)`, showing `A³ = I ↔ A = I ∨ tr A = -1`.
2. Since `tr I = 2 ≠ -1` when `char K ≠ 3`, `{A ∈ SL₂(K) | A³ = 1}` splits as `{I}` plus
   `{(a, b, c) ∈ K³ | b * c = -(a² + a + 1)}`, whose cardinality is `q² - q + 1 + r * q`,
   where `r = |{a ∈ K | a² + a + 1 = 0}|`.
3. By Cauchy's theorem on `Kˣ` (order `q - 1`) and the factorization `a² + a + 1 = (a - ω)(a - ω²)`,
   we have `r = 2` (count `q² + q + 1`) when `3 ∣ q - 1`, and `r = 0` (count `q² - q + 1`) otherwise.
4. Both regimes occur for arbitrarily large characteristic and cardinality: `K = GaloisField p 2`
   (card `p² ≡ 1 (mod 3)`) for large primes `p`, and `K = ZMod p` for infinitely many primes
   `p ≡ 2 (mod 3)` (Euclid's argument on `3 * m! - 1`). Hence no polynomial `P ∈ ℝ[X]` can match
   both `q² + q + 1` and `q² - q + 1` on arbitrarily large `q`.
-/

namespace OMA.S_mo_397393.ProofAux

private lemma sl2_sq {K : Type*} [Field K] (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A.1 ^ 2 = A.1.trace • A.1 - 1 := by
  set M : Matrix (Fin 2) (Fin 2) K := A.1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact A.2
  clear_value M
  ext i j
  rw [sq, Matrix.trace_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination -hdet

private lemma sl2_cube_eq_one_iff {K : Type*} [Field K]
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    A ^ 3 = 1 ↔ A = 1 ∨ A.1.trace = -1 := by
  set M : Matrix (Fin 2) (Fin 2) K := A.1
  set t : K := M.trace
  have hM2 : M ^ 2 = t • M - 1 := sl2_sq A
  have hM3 : M ^ 3 = (t ^ 2 - 1) • M - t • (1 : Matrix (Fin 2) (Fin 2) K) := by
    calc
      M ^ 3 = M ^ 2 * M := by rw [pow_succ]
      _ = (t • M - 1) * M := by rw [hM2]
      _ = t • M ^ 2 - M := by rw [sub_mul, one_mul, Algebra.smul_mul_assoc, sq]
      _ = t • (t • M - 1) - M := by rw [hM2]
      _ = (t ^ 2 - 1) • M - t • (1 : Matrix (Fin 2) (Fin 2) K) := by
        rw [smul_sub, smul_smul, ← sq, sub_smul, one_smul]
        abel
  have hfac : M ^ 3 - 1 = (t + 1) • ((t - 1) • M - 1) := by
    rw [hM3, smul_sub, smul_smul]
    have h1 : (t + 1) * (t - 1) = t ^ 2 - 1 := by ring
    rw [h1, add_smul, one_smul]
    abel
  constructor
  · intro hA
    have hM3_one : M ^ 3 = 1 := by
      have h := congrArg Subtype.val hA
      simpa [M, Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] using h
    by_cases ht : t = -1
    · exact Or.inr ht
    · left
      have ht1 : t + 1 ≠ 0 := by
        intro h0
        apply ht
        linear_combination h0
      have hzero : (t + 1) • ((t - 1) • M - 1) = 0 := by
        rw [← hfac, hM3_one, sub_self]
      have hlin : (t - 1) • M = 1 := by
        have hinv := congrArg ((t + 1)⁻¹ • ·) hzero
        rw [smul_smul, inv_mul_cancel₀ ht1, one_smul, smul_zero] at hinv
        exact sub_eq_zero.mp hinv
      have htsub : t - 1 ≠ 0 := by
        intro h0
        have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X 0 0) hlin
        simp [h0] at h00
      set lam : K := (t - 1)⁻¹
      have hM_scal : M = lam • (1 : Matrix (Fin 2) (Fin 2) K) := by
        have hinv := congrArg ((t - 1)⁻¹ • ·) hlin
        rw [smul_smul, inv_mul_cancel₀ htsub, one_smul] at hinv
        exact hinv
      have hlam2 : lam ^ 2 = 1 := by
        have hdet : M.det = 1 := A.2
        rw [hM_scal] at hdet
        simpa [Matrix.det_fin_two, sq] using hdet
      have hlam3 : lam ^ 3 = 1 := by
        have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) K => X 0 0) hM3_one
        rw [hM_scal, smul_pow, one_pow] at h00
        simpa using h00
      have hlam : lam = 1 := by
        calc
          lam = lam * 1 := (mul_one lam).symm
          _ = lam * lam ^ 2 := by rw [hlam2]
          _ = lam ^ 3 := by ring
          _ = 1 := hlam3
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_one]
      simpa [M, hlam] using hM_scal
  · rintro (rfl | ht)
    · exact one_pow 3
    · apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
      have hzero : M ^ 3 - 1 = 0 := by
        rw [hfac, ht, neg_add_cancel, zero_smul]
      exact sub_eq_zero.mp hzero

private lemma card_mul_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] (s : K) :
    (Finset.univ.filter (fun p : K × K => p.1 * p.2 = s)).card =
      if s = 0 then 2 * Fintype.card K - 1 else Fintype.card K - 1 := by
  by_cases hs : s = 0
  · subst hs
    rw [if_pos rfl]
    let S₁ : Finset (K × K) := Finset.univ.filter (fun p => p.1 = 0)
    let S₂ : Finset (K × K) := Finset.univ.filter (fun p => p.2 = 0)
    have hunion : Finset.univ.filter (fun p : K × K => p.1 * p.2 = 0) = S₁ ∪ S₂ := by
      ext p
      simp [S₁, S₂, mul_eq_zero]
    have hinter : S₁ ∩ S₂ = {(0, 0)} := by
      ext ⟨b, c⟩
      simp [S₁, S₂]
    have hS₁ : S₁.card = Fintype.card K := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.1 = 0 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = 0 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (h1.trans h2.symm) h
      · intro c _
        exact ⟨(0, c), by simp [S₁], rfl⟩
    have hS₂ : S₂.card = Fintype.card K := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 : p₁.2 = 0 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.2 = 0 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (h1.trans h2.symm)
      · intro b _
        exact ⟨(b, 0), by simp [S₂], rfl⟩
    have hadd := Finset.card_union_add_card_inter S₁ S₂
    rw [← hunion, hinter, Finset.card_singleton, hS₁, hS₂] at hadd
    omega
  · rw [if_neg hs]
    have herase : (Finset.univ.erase (0 : K)).card = Fintype.card K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rw [← herase]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have hmul : p.1 * p.2 = s := (Finset.mem_filter.mp hp).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      rw [h0, zero_mul] at hmul
      exact hs hmul.symm
    · intro p₁ hp₁ p₂ hp₂ h1
      have hm₁ : p₁.1 * p₁.2 = s := (Finset.mem_filter.mp hp₁).2
      have hm₂ : p₂.1 * p₂.2 = s := (Finset.mem_filter.mp hp₂).2
      have hne : p₁.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hm₁
        exact hs hm₁.symm
      have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ hne (hm₁.trans (hm₂.symm.trans (by rw [h1])))
      exact Prod.ext h1 h2
    · intro b hb
      have hne : b ≠ 0 := (Finset.mem_erase.mp hb).1
      refine ⟨(b, s / b), ?_, rfl⟩
      simp [mul_div_cancel₀ s hne]

private lemma card_sl2_cube_roots {K : Type*} [Field K] [Fintype K] (h3 : (3 : K) ≠ 0) :
    (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
      if 3 ∣ Fintype.card K - 1 then
        (Fintype.card K : ℝ) ^ 2 + (Fintype.card K : ℝ) + 1
      else
        (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) + 1 := by
  classical
  set q : ℕ := Fintype.card K
  have hq_ge : 1 ≤ q := Fintype.card_pos
  have htr_one : ((1 : Matrix.SpecialLinearGroup (Fin 2) K).1).trace ≠ -1 := by
    intro h
    rw [Matrix.SpecialLinearGroup.coe_one] at h
    simp [Matrix.trace] at h
    apply h3
    linear_combination h
  let e1 : {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} ≃
      Unit ⊕ {A : Matrix.SpecialLinearGroup (Fin 2) K // A.1.trace = -1} :=
    { toFun := fun ⟨A, hA⟩ =>
        if h1 : A = 1 then Sum.inl ()
        else Sum.inr ⟨A, (sl2_cube_eq_one_iff A).mp hA |>.resolve_left h1⟩
      invFun := fun
        | Sum.inl () => ⟨1, one_pow 3⟩
        | Sum.inr ⟨A, htr⟩ => ⟨A, (sl2_cube_eq_one_iff A).mpr (Or.inr htr)⟩
      left_inv := by
        rintro ⟨A, hA⟩
        by_cases h1 : A = 1
        · subst h1; simp
        · simp [h1]
      right_inv := by
        rintro (⟨⟩ | ⟨A, htr⟩)
        · simp
        · have hne : A ≠ 1 := by
            rintro rfl
            exact htr_one htr
          simp [hne] }
  let e2 : {A : Matrix.SpecialLinearGroup (Fin 2) K // A.1.trace = -1} ≃
      (a : K) × {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} :=
    { toFun := fun ⟨A, htr⟩ =>
        ⟨A.1 0 0, ⟨(A.1 0 1, A.1 1 0), by
          have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
            rw [← Matrix.det_fin_two]
            exact A.2
          have htr' : A.1 0 0 + A.1 1 1 = -1 := by
            simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
          linear_combination A.1 0 0 * htr' - hdet⟩⟩
      invFun := fun ⟨a, ⟨(b, c), hbc⟩⟩ =>
        ⟨⟨!![a, b; c, -1 - a], by
          simp [Matrix.det_fin_two]
          linear_combination -hbc⟩, by
          simp [Matrix.trace, Fin.sum_univ_two]⟩
      left_inv := by
        rintro ⟨A, htr⟩
        have htr' : A.1 0 0 + A.1 1 1 = -1 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using htr
        apply Subtype.ext
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        linear_combination -htr'
      right_inv := by
        rintro ⟨a, ⟨⟨b, c⟩, hbc⟩⟩
        rfl }
  set R : Finset K := Finset.univ.filter (fun a : K => a ^ 2 + a + 1 = 0)
  have hcard_nat : Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      1 + q * (q - 1) + R.card * q := by
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_congr e2, Fintype.card_sigma]
    have hsum : ∑ a : K, Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
        q * (q - 1) + R.card * q := by
      have hterm : ∀ a : K,
          Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
            (q - 1) + if a ^ 2 + a + 1 = 0 then q else 0 := by
        intro a
        have hsub : Fintype.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} =
            if -(a ^ 2 + a + 1) = 0 then 2 * q - 1 else q - 1 := by
          rw [Fintype.card_subtype]
          convert card_mul_eq (-(a ^ 2 + a + 1))
        rw [hsub, neg_eq_zero]
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rfl
    rw [hsum, add_assoc]
  have hcard_real : (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
      (q : ℝ) ^ 2 - (q : ℝ) + 1 + (R.card : ℝ) * (q : ℝ) := by
    rw [hcard_nat]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hq_ge]
    ring
  rw [hcard_real]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases hdvd : 3 ∣ q - 1
  · rw [if_pos hdvd]
    have hR : R.card = 2 := by
      have h3u : 3 ∣ Fintype.card Kˣ := by
        rw [Fintype.card_units]
        exact hdvd
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) 3 h3u
      have hu' := orderOf_eq_prime_iff.mp hu
      set ω : K := (u : K)
      have hω3 : ω ^ 3 = 1 := by
        have h := congrArg Units.val hu'.1
        simpa [ω] using h
      have hω1 : ω ≠ 1 := by
        intro h
        exact hu'.2 (Units.ext h)
      have hω0 : ω ≠ 0 := u.ne_zero
      have hω : ω ^ 2 + ω + 1 = 0 := by
        have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
      have hω_ne_sq : ω ≠ ω ^ 2 := by
        intro h
        have hfac : ω * (ω - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact hω0 h0
        · exact hω1 (sub_eq_zero.mp h1)
      have hReq : R = {ω, ω ^ 2} := by
        ext a
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        have hpoly : a ^ 2 + a + 1 = (a - ω) * (a - ω ^ 2) := by
          linear_combination (a + 1 - ω) * hω
        rw [hpoly, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      rw [hReq, Finset.card_pair hω_ne_sq]
    rw [hR]
    push_cast
    ring
  · rw [if_neg hdvd]
    have hR : R = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hroot : a ^ 2 + a + 1 = 0 := (Finset.mem_filter.mp ha).2
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0] at hroot
        norm_num at hroot
      have ha1 : a ≠ 1 := by
        intro h1
        rw [h1] at hroot
        apply h3
        linear_combination hroot
      let u : Kˣ := Units.mk0 a ha0
      have hu3 : u ^ 3 = 1 := by
        apply Units.ext
        change a ^ 3 = 1
        linear_combination (a - 1) * hroot
      have hu1 : u ≠ 1 := by
        intro h1
        exact ha1 (congrArg Units.val h1)
      have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu1
      have h3u : 3 ∣ Fintype.card Kˣ := hord ▸ orderOf_dvd_card
      rw [Fintype.card_units] at h3u
      exact hdvd h3u
    rw [hR, Finset.card_empty]
    simp

private lemma exists_prime_mod_three_eq_two (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 3 = 2 := by
  let k : ℕ := max M 2
  have hk2 : 2 ≤ k := le_max_right M 2
  have hfac : 2 ≤ k.factorial := by
    calc
      2 = Nat.factorial 2 := by decide
      _ ≤ k.factorial := Nat.factorial_le hk2
  let m : ℕ := 3 * k.factorial - 1
  have hm_pos : 0 < m := by omega
  have hm_mod : m % 3 = 2 := by omega
  have hprod_mod : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro hall
        rw [List.prod_cons, Nat.mul_mod, hall a (by simp), ih fun x hx => hall x (by simp [hx])]
  have hex : ∃ p ∈ m.primeFactorsList, p % 3 = 2 := by
    by_contra hno
    push Not at hno
    have hall : ∀ p ∈ m.primeFactorsList, p % 3 = 1 := by
      intro p hp
      have hne2 : p % 3 ≠ 2 := hno p hp
      have hne0 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
        have h3m : 3 ∣ m := h3p.trans (Nat.dvd_of_mem_primeFactorsList hp)
        have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
        omega
      omega
    have h1 := hprod_mod m.primeFactorsList hall
    rw [Nat.prod_primeFactorsList hm_pos.ne'] at h1
    omega
  obtain ⟨p, hpm, hpmod⟩ := hex
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hpm
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hpm
  have hMlt : M < p := by
    by_contra hle
    push Not at hle
    have hpk : p ≤ k := hle.trans (le_max_left M 2)
    have hpfac : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
    have hp3 : p ∣ 3 * k.factorial := dvd_mul_of_dvd_right hpfac 3
    have hm1 : m + 1 = 3 * k.factorial := by omega
    rw [← hm1] at hp3
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hp3
    exact hp.not_dvd_one hp1
  exact ⟨p, hMlt, hp, hpmod⟩

private lemma poly_eq_zero_of_unbounded_roots (Q : Polynomial ℝ)
    (h : ∀ M : ℕ, ∃ x : ℝ, (M : ℝ) < x ∧ Q.eval x = 0) : Q = 0 := by
  by_contra hQ
  have hbound : ∃ B : ℝ, ∀ x ∈ Q.roots.toFinset, x ≤ B := by
    by_cases hne : Q.roots.toFinset.Nonempty
    · obtain ⟨b, _, hb⟩ := Finset.exists_max_image Q.roots.toFinset id hne
      exact ⟨b, hb⟩
    · refine ⟨0, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨x, hxgt, hxeq⟩ := h (Nat.ceil (max B 0))
  have hxmem : x ∈ Q.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hxeq)
  have hxle : x ≤ B := hB x hxmem
  have hBle : B ≤ (Nat.ceil (max B 0) : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
  linarith

lemma main_proof :
    ¬ ∃ (P : Polynomial ℝ) (N : ℕ),
      ∀ (K : Type) [Field K] [Fintype K],
        N < ringChar K →
        (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} : ℝ) =
          P.eval (Fintype.card K : ℝ) := by
  rintro ⟨P, N, hP⟩
  let Q₁ : Polynomial ℝ := P - (Polynomial.X ^ 2 + Polynomial.X + 1)
  let Q₂ : Polynomial ℝ := P - (Polynomial.X ^ 2 - Polynomial.X + 1)
  have hQ₁ : Q₁ = 0 := by
    apply poly_eq_zero_of_unbounded_roots
    intro M
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (max N 3) M + 1)
    have : Fact p.Prime := ⟨hp⟩
    have : Fintype (GaloisField p 2) := Fintype.ofFinite (GaloisField p 2)
    have hchar : ringChar (GaloisField p 2) = p := ringChar.eq_iff.mpr inferInstance
    have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card (p := p) (n := 2) (by decide)]
    have hNlt : N < ringChar (GaloisField p 2) := by omega
    have h3 : (3 : GaloisField p 2) ≠ 0 := by
      intro h0
      have hdvd : ringChar (GaloisField p 2) ∣ 3 :=
        (ringChar.spec (R := GaloisField p 2) 3).mp (by simpa using h0)
      have hle : ringChar (GaloisField p 2) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h3dvd : 3 ∣ Fintype.card (GaloisField p 2) - 1 := by
      rw [hcard, Nat.dvd_iff_mod_eq_zero]
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
        have h3eq : p = 3 := (hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by decide) |>.symm
        omega
      have hsq : p ^ 2 % 3 = 1 := by
        rw [sq, Nat.mul_mod]
        have : p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases this with h | h <;> simp [h]
      have hp2ge : 1 ≤ p ^ 2 := by nlinarith
      omega
    have hcount := card_sl2_cube_roots (K := GaloisField p 2) h3
    rw [if_pos h3dvd] at hcount
    have heq := (hP (GaloisField p 2) hNlt).symm.trans hcount
    refine ⟨(Fintype.card (GaloisField p 2) : ℝ), ?_, ?_⟩
    · rw [hcard]
      have hp_M : M < p := by omega
      have hp_ge2 : 2 ≤ p := by omega
      have hMlt : M < p ^ 2 := by nlinarith
      exact_mod_cast hMlt
    · simp only [Q₁, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      linarith
  have hQ₂ : Q₂ = 0 := by
    apply poly_eq_zero_of_unbounded_roots
    intro M
    obtain ⟨p, hpM, hp, hpmod⟩ := exists_prime_mod_three_eq_two (max (max N 3) M)
    have : Fact p.Prime := ⟨hp⟩
    have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hNlt : N < ringChar (ZMod p) := by omega
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : ringChar (ZMod p) ∣ 3 :=
        (ringChar.spec (R := ZMod p) 3).mp (by simpa using h0)
      have hle : ringChar (ZMod p) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h3ndvd : ¬ 3 ∣ Fintype.card (ZMod p) - 1 := by
      rw [hcard, Nat.dvd_iff_mod_eq_zero]
      omega
    have hcount := card_sl2_cube_roots (K := ZMod p) h3
    rw [if_neg h3ndvd] at hcount
    have heq := (hP (ZMod p) hNlt).symm.trans hcount
    refine ⟨(Fintype.card (ZMod p) : ℝ), ?_, ?_⟩
    · rw [hcard]
      have hMlt : M < p := by omega
      exact_mod_cast hMlt
    · simp only [Q₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      linarith
  have h2X : (Q₂ - Q₁).eval 1 = 0 := by
    rw [hQ₁, hQ₂, sub_self, Polynomial.eval_zero]
  simp only [Q₁, Q₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h2X
  linarith

end OMA.S_mo_397393.ProofAux

theorem OMA.solution : type_of% @OMA.S_mo_397393.main :=
  OMA.S_mo_397393.ProofAux.main_proof
