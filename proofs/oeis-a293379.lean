import OMAStatements.S_oeis_a293379
import Mathlib

/-!
# Proof of `oeis-a293379`

Proves that every coefficient of `A = exp( Sum_{n>=1} A052886(n) x^n / n )` is an integer,
where `F` satisfies `F(0) = 0`, `F - F^2 = exp(x) - 1`, and `A` satisfies `A(0) = 1` and
`x A' = A * Sum_{n>=0} (n! [x^n] F) x^n`.

Method (elementary, completely self-contained):
1. Catalan expansion: `F = Sum_{k>=1} C_{k-1} (exp(x) - 1)^k`, proved via finite truncations and
   uniqueness of `IsEgfA052886`.
2. Combinatorial interpretation: `m! [x^m] (exp(x) - 1)^k` equals the number of surjections
   `Fin m -> Fin k`, proved by induction on `k` using fibers of `Fin.last k`.
3. Cyclic shift action on surjections: partitioning surjections `Fin m -> Fin k` by their minimal
   cyclic period `d | m` and observing that cyclic shifts act freely on aperiodic surjections
   `Fin d -> Fin k` yields `m! [x^m] F = Sum_{d | m} d * M(d)` with `M(d) : Nat`.
4. Euler transform in `PowerSeries Int`: the infinite product `Prod_{d>=1} (1 - x^d)^{-M(d)}`
   constructed via `geom d = Sum_{r>=0} x^{d r}` in `PowerSeries Int` maps to a rational power
   series satisfying `IsGf F`, which by uniqueness equals `A`.
-/

namespace OMA.Proof_oeis_a293379

open PowerSeries Finset OMA.S_oeis_a293379

/-! ### Part 1: Catalan expansion of `F` in powers of `exp(x) - 1` -/

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {f : PowerSeries R}
    (hf : constantCoeff f = 0) : ∀ k n : ℕ, n < k → coeff n (f ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = n := by simpa using hp
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, coeff_zero_eq_constantCoeff, hf, mul_zero]
    · have h1 : p.1 < k := by omega
      rw [coeff_pow_eq_zero_of_lt hf k p.1 h1, zero_mul]

private noncomputable def U : PowerSeries ℚ := PowerSeries.exp ℚ - 1

private lemma constantCoeff_U : constantCoeff U = 0 := by
  simp [U]

private lemma coeff_U (n : ℕ) :
    coeff n U = if n = 0 then 0 else ((n.factorial : ℚ))⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    simp [U]
  · simp only [hn, ↓reduceIte, U, map_sub, coeff_exp, coeff_one, sub_zero,
      Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, one_div]

private noncomputable def G : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k ∈ Icc 1 n, (catalan (k - 1) : ℚ) * coeff n (U ^ k)

private noncomputable def G_trunc (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Icc 1 N, C (catalan (k - 1) : ℚ) * U ^ k

private lemma coeff_G_eq_G_trunc {n N : ℕ} (h : n ≤ N) :
    coeff n G = coeff n (G_trunc N) := by
  rw [G, coeff_mk, G_trunc, map_sum]
  simp_rw [coeff_C_mul]
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right h)
  intro k hk1 hk2
  rw [Finset.mem_Icc] at hk1 hk2
  have hlt : n < k := by omega
  rw [coeff_pow_eq_zero_of_lt constantCoeff_U k n hlt, mul_zero]

private lemma coeff_G_sq_eq_G_trunc_sq (n : ℕ) :
    coeff n (G ^ 2) = coeff n (G_trunc n ^ 2) := by
  rw [sq, sq, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum : p.1 + p.2 = n := by simpa using hp
  rw [coeff_G_eq_G_trunc (by omega : p.1 ≤ n), coeff_G_eq_G_trunc (by omega : p.2 ≤ n)]

private lemma isEgf_G : IsEgfA052886 G := by
  constructor
  · simp [G]
  · ext n
    rw [map_sub, coeff_G_eq_G_trunc le_rfl, coeff_G_sq_eq_G_trunc_sq n]
    have hsq : coeff n (G_trunc n ^ 2) =
        ∑ k ∈ Icc 2 n, (catalan (k - 1) : ℚ) * coeff n (U ^ k) := by
      rw [sq, G_trunc, Finset.sum_mul_sum, ← Finset.sum_product', map_sum]
      have hrewrite :
          ∑ p ∈ Icc 1 n ×ˢ Icc 1 n,
              coeff n ((C (catalan (p.1 - 1) : ℚ) * U ^ p.1) *
                (C (catalan (p.2 - 1) : ℚ) * U ^ p.2)) =
          ∑ p ∈ Icc 1 n ×ˢ Icc 1 n,
              ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ) *
                coeff n (U ^ (p.1 + p.2)) := by
        apply Finset.sum_congr rfl
        intro p _
        have heq : (C (catalan (p.1 - 1) : ℚ) * U ^ p.1) *
            (C (catalan (p.2 - 1) : ℚ) * U ^ p.2) =
            C ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ) * U ^ (p.1 + p.2) := by
          rw [pow_add, Nat.cast_mul, map_mul]
          ring
        rw [heq, coeff_C_mul]
      rw [hrewrite]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Icc 1 n ×ˢ Icc 1 n) (t := Icc 2 (2 * n))
        (g := fun p : ℕ × ℕ => p.1 + p.2)
        (f := fun p : ℕ × ℕ =>
          ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ) * coeff n (U ^ (p.1 + p.2)))
        (fun p hp => by
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [Finset.mem_Icc]
          omega)
      rw [← hfib]
      have hcut :
          ∑ k ∈ Icc 2 (2 * n),
            ∑ p ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + p.2 = k),
              ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ) * coeff n (U ^ (p.1 + p.2)) =
          ∑ k ∈ Icc 2 n,
            ∑ p ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + p.2 = k),
              ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ) * coeff n (U ^ (p.1 + p.2)) := by
        symm
        apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega))
        intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1 hk2
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [hp.2, coeff_pow_eq_zero_of_lt constantCoeff_U k n (by omega), mul_zero]
      rw [hcut]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hinner :
          ∑ p ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + p.2 = k),
            ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ) * coeff n (U ^ (p.1 + p.2)) =
          (∑ p ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + p.2 = k),
            ((catalan (p.1 - 1) * catalan (p.2 - 1) : ℕ) : ℚ)) * coeff n (U ^ k) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [hp.2]
      rw [hinner]
      congr 1
      have hcat :
          ∑ p ∈ (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 + p.2 = k),
            catalan (p.1 - 1) * catalan (p.2 - 1) = catalan (k - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [show m + 2 - 1 = m + 1 by omega, catalan_succ']
        refine Finset.sum_bij (fun p _ => (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          simp
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp₁ hp₂
          have h1 : p₁.1 - 1 = p₂.1 - 1 := congrArg Prod.fst heq
          have h2 : p₁.2 - 1 = p₂.2 - 1 := congrArg Prod.snd heq
          ext <;> omega
        · intro q hq
          have hsum : q.1 + q.2 = m := by simpa using hq
          refine ⟨(q.1 + 1, q.2 + 1), ?_, by simp⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          omega
        · intro p _
          rfl
      exact_mod_cast hcat
    rw [hsq]
    rcases n with _ | n
    · simp [G_trunc, U]
    · rw [G_trunc, map_sum]
      have hsplit : Icc 1 (n + 1) = insert 1 (Icc 2 (n + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hterm : ∑ k ∈ Icc 2 (n + 1), coeff (n + 1) (C (catalan (k - 1) : ℚ) * U ^ k) =
          ∑ k ∈ Icc 2 (n + 1), (catalan (k - 1) : ℚ) * coeff (n + 1) (U ^ k) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [coeff_C_mul]
      rw [hterm, add_sub_cancel_right, coeff_C_mul]
      simp [catalan_zero, coeff_U]

private lemma isEgf_unique {F₁ F₂ : PowerSeries ℚ}
    (h1 : IsEgfA052886 F₁) (h2 : IsEgfA052886 F₂) : F₁ = F₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff, h1.1, h2.1]
    · have heq : coeff (n + 1) (F₁ - F₁ ^ 2) = coeff (n + 1) (F₂ - F₂ ^ 2) := by
        rw [h1.2, h2.2]
      rw [map_sub, map_sub] at heq
      have hsq : coeff (n + 1) (F₁ ^ 2) = coeff (n + 1) (F₂ ^ 2) := by
        rw [sq, sq, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hsum : p.1 + p.2 = n + 1 := by simpa using hp
        rcases Nat.eq_zero_or_pos p.1 with h1z | h1p
        · rw [h1z, coeff_zero_eq_constantCoeff, h1.1, h2.1, zero_mul, zero_mul]
        · rcases Nat.eq_zero_or_pos p.2 with h2z | h2p
          · rw [h2z, coeff_zero_eq_constantCoeff, h1.1, h2.1, mul_zero, mul_zero]
          · rw [ih p.1 (by omega), ih p.2 (by omega)]
      linarith

/-! ### Part 2: Combinatorial interpretation of `m! [x^m] (exp(x) - 1)^k` -/

private abbrev Surj (m k : ℕ) := {f : Fin m → Fin k // Function.Surjective f}

private lemma card_surj_zero (m : ℕ) :
    Fintype.card (Surj m 0) = if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp only [↓reduceIte]
    have : Unique (Surj 0 0) :=
      { default := ⟨Fin.elim0, fun y => Fin.elim0 y⟩
        uniq := fun ⟨f, _⟩ => by ext x; exact Fin.elim0 x }
    exact Fintype.card_unique
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have : IsEmpty (Surj (m + 1) 0) := ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
    exact Fintype.card_eq_zero

private lemma sigma_ext_surj {m k : ℕ}
    {S₁ S₂ : {S : Finset (Fin m) // S.Nonempty}}
    {g₁ : {g : {i : Fin m // i ∉ S₁.1} → Fin k // Function.Surjective g}}
    {g₂ : {g : {i : Fin m // i ∉ S₂.1} → Fin k // Function.Surjective g}}
    (hS : S₁ = S₂)
    (hg : ∀ (i : Fin m) (h₁ : i ∉ S₁.1) (h₂ : i ∉ S₂.1), g₁.1 ⟨i, h₁⟩ = g₂.1 ⟨i, h₂⟩) :
    (⟨S₁, g₁⟩ : Σ S : {S : Finset (Fin m) // S.Nonempty},
      {g : {i : Fin m // i ∉ S.1} → Fin k // Function.Surjective g}) = ⟨S₂, g₂⟩ := by
  subst hS
  congr 1
  apply Subtype.ext
  funext ⟨i, hi⟩
  exact hg i hi hi

private lemma card_surj_succ (m k : ℕ) :
    Fintype.card (Surj m (k + 1)) =
      ∑ b ∈ Icc 1 m, m.choose b * Fintype.card (Surj (m - b) k) := by
  let e : Surj m (k + 1) ≃
      Σ S : {S : Finset (Fin m) // S.Nonempty},
        {g : {i : Fin m // i ∉ S.1} → Fin k // Function.Surjective g} :=
    { toFun := fun ⟨f, hf⟩ =>
        let S : Finset (Fin m) := Finset.univ.filter (fun i => f i = Fin.last k)
        have hS : S.Nonempty := by
          obtain ⟨i, hi⟩ := hf (Fin.last k)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        let g : {i : Fin m // i ∉ S} → Fin k := fun ⟨i, hi⟩ =>
          have hne : f i ≠ Fin.last k := by
            intro heq
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          (f i).castPred hne
        have hg : Function.Surjective g := fun y => by
          obtain ⟨i, hi⟩ := hf y.castSucc
          have hiS : i ∉ S := by
            intro hmem
            have := (Finset.mem_filter.mp hmem).2
            rw [hi] at this
            exact Fin.castSucc_ne_last y this
          refine ⟨⟨i, hiS⟩, ?_⟩
          simp [g, hi]
        ⟨⟨S, hS⟩, ⟨g, hg⟩⟩
      invFun := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ =>
        let f : Fin m → Fin (k + 1) := fun i =>
          if h : i ∈ S then Fin.last k else (g ⟨i, h⟩).castSucc
        have hf : Function.Surjective f := fun y => by
          refine Fin.lastCases ?_ ?_ y
          · obtain ⟨i, hi⟩ := hS
            exact ⟨i, by simp [f, hi]⟩
          · intro j
            obtain ⟨⟨i, hi⟩, hij⟩ := hg j
            exact ⟨i, by simp [f, hi, hij]⟩
        ⟨f, hf⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext i
        dsimp
        split_ifs with h
        · exact (Finset.mem_filter.mp h).2.symm
        · exact Fin.castSucc_castPred _ _
      right_inv := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ => by
        have hSeq : Finset.univ.filter (fun i =>
            (if h : i ∈ S then Fin.last k else (g ⟨i, h⟩).castSucc) = Fin.last k) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · simp [h]
          · simp [h, Fin.castSucc_ne_last]
        refine sigma_ext_surj (Subtype.ext hSeq) ?_
        intro i hi₁ hi₂
        simp [hi₂] }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hcard : ∀ S : {S : Finset (Fin m) // S.Nonempty},
      Fintype.card {g : {i : Fin m // i ∉ S.1} → Fin k // Function.Surjective g} =
        Fintype.card (Surj (m - S.1.card) k) := by
    intro ⟨S, _⟩
    have hcomp : Fintype.card {i : Fin m // i ∉ S} = m - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    let eqv : {i : Fin m // i ∉ S} ≃ Fin (m - S.card) := Fintype.equivFinOfCardEq hcomp
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨g, hg⟩ => ⟨g ∘ eqv.symm, hg.comp eqv.symm.surjective⟩
        invFun := fun ⟨g, hg⟩ => ⟨g ∘ eqv, hg.comp eqv.surjective⟩
        left_inv := fun ⟨g, _⟩ => by ext x; simp
        right_inv := fun ⟨g, _⟩ => by ext x; simp }
  simp_rw [hcard]
  have hsub : ∑ x : {S : Finset (Fin m) // S.Nonempty}, Fintype.card (Surj (m - x.1.card) k) =
      ∑ S ∈ Finset.univ.filter (Finset.Nonempty (α := Fin m)),
        Fintype.card (Surj (m - S.card) k) := by
    rw [← Finset.sum_subtype (Finset.univ.filter Finset.Nonempty) (fun S => by simp)
      (fun S => Fintype.card (Surj (m - S.card) k))]
  rw [hsub]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (Finset.Nonempty (α := Fin m)))
    (t := Icc 1 m)
    (g := Finset.card)
    (f := fun S : Finset (Fin m) => Fintype.card (Surj (m - S.card) k))
    (fun S hS => by
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_Icc]
      exact ⟨Finset.Nonempty.card_pos hS.2, by simpa using S.card_le_univ⟩)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_Icc] at hb
  have hsum : ∑ S ∈ (Finset.univ.filter Finset.Nonempty).filter (fun S : Finset (Fin m) => S.card = b),
      Fintype.card (Surj (m - S.card) k) =
      ((Finset.univ.filter Finset.Nonempty).filter (fun S : Finset (Fin m) => S.card = b)).card *
        Fintype.card (Surj (m - b) k) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [hS.2]
  rw [hsum]
  congr 1
  have hset : (Finset.univ.filter Finset.Nonempty).filter (fun S : Finset (Fin m) => S.card = b) =
      Finset.powersetCard b (Finset.univ : Finset (Fin m)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨Finset.card_pos.mp (by omega), h⟩
  rw [hset, Finset.card_powersetCard, Finset.card_fin]

private lemma factorial_mul_coeff_U_pow (k m : ℕ) :
    (m.factorial : ℚ) * coeff m (U ^ k) = (Fintype.card (Surj m k) : ℚ) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, card_surj_zero]
    rcases m with _ | m
    · simp
    · simp
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.mul_sum, card_surj_succ, Nat.cast_sum]
    have h1 : ∑ p ∈ HasAntidiagonal.antidiagonal m,
        (m.factorial : ℚ) * (coeff p.1 (U ^ k) * coeff p.2 U) =
      ∑ p ∈ (HasAntidiagonal.antidiagonal m).filter (fun p => 1 ≤ p.2),
        (m.factorial : ℚ) * (coeff p.1 (U ^ k) * coeff p.2 U) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp1 hp2
      simp only [Finset.mem_filter, not_and, not_le] at hp2
      have hp2z : p.2 = 0 := by have := hp2 hp1; omega
      rw [hp2z, coeff_U, if_pos rfl, mul_zero, mul_zero]
    rw [h1]
    rw [Finset.sum_bij (fun p _ => p.2)]
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hsum : p.1 + p.2 = m := by simpa using hp.1
      rw [Finset.mem_Icc]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.1 + p₁.2 = m := by simpa using hp₁.1
      have h2 : p₂.1 + p₂.2 = m := by simpa using hp₂.1
      ext <;> omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨(m - b, b), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨by simp; omega, hb.1⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hsum : p.1 + p.2 = m := by simpa using hp.1
      have hp2ne : p.2 ≠ 0 := by omega
      have hp1 : m - p.2 = p.1 := by omega
      rw [hp1, coeff_U, if_neg hp2ne, Nat.cast_mul, ← ih p.1]
      have hchoose : (m.choose p.2 : ℚ) * (p.2.factorial : ℚ) * (p.1.factorial : ℚ) =
          (m.factorial : ℚ) := by
        have hnat : m.choose p.2 * p.2.factorial * (m - p.2).factorial = m.factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega)
        rw [hp1] at hnat
        exact_mod_cast hnat
      have hfacne : (p.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
      field_simp [hfacne]
      rw [← hchoose]
      ring

private lemma factorial_mul_coeff_F (F : PowerSeries ℚ) (hF : IsEgfA052886 F) (m : ℕ) :
    (m.factorial : ℚ) * coeff m F =
      ∑ k ∈ Icc 1 m, (catalan (k - 1) : ℚ) * (Fintype.card (Surj m k) : ℚ) := by
  have hFG : F = G := isEgf_unique hF isEgf_G
  rw [hFG, G, coeff_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← factorial_mul_coeff_U_pow k m]
  ring

/-! ### Part 3: Cyclic shift action on surjections -/

private def shift {m : ℕ} (hm : 0 < m) (d : ℕ) (i : Fin m) : Fin m :=
  ⟨(i.val + d) % m, Nat.mod_lt _ hm⟩

private lemma shift_zero {m : ℕ} (hm : 0 < m) (i : Fin m) : shift hm 0 i = i := by
  ext
  simp [shift, Nat.mod_eq_of_lt i.isLt]

private lemma shift_add {m : ℕ} (hm : 0 < m) (a b : ℕ) (i : Fin m) :
    shift hm (a + b) i = shift hm b (shift hm a i) := by
  ext
  simp only [shift, Nat.mod_add_mod, add_assoc]

private lemma shift_self {m : ℕ} (hm : 0 < m) (i : Fin m) : shift hm m i = i := by
  ext
  simp [shift, Nat.mod_eq_of_lt i.isLt]

private def IsPeriod {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin k) (d : ℕ) : Prop :=
  0 < d ∧ ∀ i : Fin m, f (shift hm d i) = f i

private lemma isPeriod_self {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin k) : IsPeriod hm f m :=
  ⟨hm, fun i => by rw [shift_self]⟩

private noncomputable def minPer {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin k) : ℕ :=
  open Classical in Nat.find (⟨m, isPeriod_self hm f⟩ : ∃ d, IsPeriod hm f d)

private lemma minPer_spec {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin k) :
    IsPeriod hm f (minPer hm f) := by
  classical
  exact Nat.find_spec ⟨m, isPeriod_self hm f⟩

private lemma minPer_le {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin k) {d : ℕ}
    (hd : IsPeriod hm f d) : minPer hm f ≤ d := by
  classical
  exact Nat.find_min' ⟨m, isPeriod_self hm f⟩ hd

private lemma period_mul {m k : ℕ} (hm : 0 < m) {f : Fin m → Fin k} {a : ℕ}
    (ha : ∀ i, f (shift hm a i) = f i) : ∀ c i, f (shift hm (c * a) i) = f i
  | 0, i => by simp [shift_zero]
  | c + 1, i => by
    rw [add_mul, one_mul, shift_add, ha, period_mul hm ha c i]

private lemma period_sub {m k : ℕ} (hm : 0 < m) {f : Fin m → Fin k} {a b : ℕ}
    (ha : ∀ i, f (shift hm a i) = f i) (hb : ∀ i, f (shift hm b i) = f i) (hle : b ≤ a) :
    ∀ i, f (shift hm (a - b) i) = f i := by
  intro i
  calc f (shift hm (a - b) i)
      = f (shift hm b (shift hm (a - b) i)) := (hb _).symm
    _ = f (shift hm (a - b + b) i) := by rw [← shift_add]
    _ = f (shift hm a i) := by rw [Nat.sub_add_cancel hle]
    _ = f i := ha i

private lemma minPer_dvd_of_period {m k : ℕ} (hm : 0 < m) {f : Fin m → Fin k} {a : ℕ}
    (ha : ∀ i, f (shift hm a i) = f i) : minPer hm f ∣ a := by
  set d := minPer hm f
  have hd : IsPeriod hm f d := minPer_spec hm f
  have hmod : ∀ i, f (shift hm (a % d) i) = f i := by
    have hmul : ∀ i, f (shift hm ((a / d) * d) i) = f i := period_mul hm hd.2 (a / d)
    have hle : (a / d) * d ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a d
    have hsub : a - (a / d) * d = a % d := by
      have hdiv := Nat.div_add_mod a d
      rw [mul_comm (a / d) d]
      omega
    rw [← hsub]
    exact period_sub hm ha hmul hle
  by_contra hndvd
  have hpos : 0 < a % d := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hle : d ≤ a % d := minPer_le hm f ⟨hpos, hmod⟩
  exact absurd (lt_of_le_of_lt hle (Nat.mod_lt a hd.1)) (lt_irrefl d)

private lemma minPer_dvd {m k : ℕ} (hm : 0 < m) (f : Fin m → Fin k) : minPer hm f ∣ m :=
  minPer_dvd_of_period hm (isPeriod_self hm f).2

private lemma apply_mod_period {m k : ℕ} (hm : 0 < m) {f : Fin m → Fin k} {d : ℕ}
    (hd : 0 < d) (hper : ∀ i, f (shift hm d i) = f i) (hdvd : d ∣ m) (i : Fin m) :
    f ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩ = f i := by
  have h1 : f (shift hm ((i.val / d) * d)
      ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩) =
      f ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hm hdvd)⟩ :=
    period_mul hm hper (i.val / d) _
  rw [← h1]
  congr 1
  ext
  simp only [shift]
  have hsum : i.val % d + i.val / d * d = i.val := by
    have := Nat.div_add_mod i.val d
    linarith
  rw [hsum, Nat.mod_eq_of_lt i.isLt]

private abbrev Aper {d : ℕ} (hd : 0 < d) (k : ℕ) := {g : Surj d k // minPer hd g.1 = d}

private noncomputable def periodEquivAper {m d k : ℕ} (hm : 0 < m) (hd : 0 < d) (hdvd : d ∣ m) :
    {f : Surj m k // minPer hm f.1 = d} ≃ Aper hd k where
  toFun := fun ⟨⟨f, hf⟩, hper⟩ =>
    have hdm : d ≤ m := Nat.le_of_dvd hm hdvd
    have hfp : ∀ i, f (shift hm d i) = f i := by
      rw [← hper]; exact (minPer_spec hm f).2
    let g : Fin d → Fin k := fun j => f ⟨j.val, lt_of_lt_of_le j.isLt hdm⟩
    have hg : Function.Surjective g := fun y => by
      obtain ⟨i, hi⟩ := hf y
      refine ⟨⟨i.val % d, Nat.mod_lt _ hd⟩, ?_⟩
      change f ⟨i.val % d, _⟩ = y
      rw [apply_mod_period hm hd hfp hdvd i, hi]
    have hmin : minPer hd g = d := by
      apply le_antisymm
      · exact minPer_le hd g (isPeriod_self hd g)
      · calc d = minPer hm f := hper.symm
          _ ≤ minPer hd g := by
            apply minPer_le hm f
            refine ⟨(minPer_spec hd g).1, fun i => ?_⟩
            set r := minPer hd g
            have hr := (minPer_spec hd g).2
            calc f (shift hm r i)
                = f ⟨((i.val + r) % m) % d, lt_of_lt_of_le (Nat.mod_lt _ hd) hdm⟩ :=
                  (apply_mod_period hm hd hfp hdvd (shift hm r i)).symm
              _ = g ⟨(i.val + r) % d, Nat.mod_lt _ hd⟩ := by
                  simp only [g, Nat.mod_mod_of_dvd _ hdvd]
              _ = g (shift hd r ⟨i.val % d, Nat.mod_lt _ hd⟩) := by
                  congr 1; ext; simp [shift, Nat.mod_add_mod]
              _ = g ⟨i.val % d, Nat.mod_lt _ hd⟩ := hr _
              _ = f i := apply_mod_period hm hd hfp hdvd i
    ⟨⟨g, hg⟩, hmin⟩
  invFun := fun ⟨⟨g, hg⟩, hmin⟩ =>
    have hdm : d ≤ m := Nat.le_of_dvd hm hdvd
    let f : Fin m → Fin k := fun i => g ⟨i.val % d, Nat.mod_lt _ hd⟩
    have hf : Function.Surjective f := fun y => by
      obtain ⟨j, hj⟩ := hg y
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hdm⟩, ?_⟩
      simp [f, Nat.mod_eq_of_lt j.isLt, hj]
    have hfd : IsPeriod hm f d := by
      refine ⟨hd, fun i => ?_⟩
      simp only [f, shift, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
    have hminf : minPer hm f = d := by
      apply le_antisymm
      · exact minPer_le hm f hfd
      · calc d = minPer hd g := hmin.symm
          _ ≤ minPer hm f := by
            apply minPer_le hd g
            refine ⟨(minPer_spec hm f).1, fun j => ?_⟩
            set r := minPer hm f
            have hr := (minPer_spec hm f).2
            have hj : g ⟨j.val % d, Nat.mod_lt _ hd⟩ = g j := by
              congr 1; ext; exact Nat.mod_eq_of_lt j.isLt
            calc g (shift hd r j)
                = g ⟨((j.val + r) % m) % d, Nat.mod_lt _ hd⟩ := by
                  congr 1; ext; simp [shift, Nat.mod_mod_of_dvd _ hdvd]
              _ = f (shift hm r ⟨j.val, lt_of_lt_of_le j.isLt hdm⟩) := rfl
              _ = f ⟨j.val, lt_of_lt_of_le j.isLt hdm⟩ := hr _
              _ = g j := hj
    ⟨⟨f, hf⟩, hminf⟩
  left_inv := fun ⟨⟨f, hf⟩, hper⟩ => by
    have hfp : ∀ i, f (shift hm d i) = f i := by
      rw [← hper]; exact (minPer_spec hm f).2
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact apply_mod_period hm hd hfp hdvd i
  right_inv := fun ⟨⟨g, hg⟩, hmin⟩ => by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change g ⟨j.val % d, _⟩ = g j
    congr 1
    ext
    exact Nat.mod_eq_of_lt j.isLt

private def shiftAper {d k : ℕ} (hd : 0 < d) (r : ℕ) (g : Aper hd k) : Aper hd k :=
  let g' : Fin d → Fin k := fun j => g.1.1 (shift hd r j)
  have hshift_back : ∀ j : Fin d, shift hd r (shift hd (d - r % d) j) = j := by
    intro j
    rw [← shift_add]
    ext
    simp only [shift]
    have hle : r % d ≤ d := le_of_lt (Nat.mod_lt r hd)
    have h1 : d - r % d + r = (1 + r / d) * d := by
      have hdiv := Nat.div_add_mod r d
      rw [add_mul, one_mul, mul_comm (r / d) d]
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hg' : Function.Surjective g' := fun y => by
    obtain ⟨j, hj⟩ := g.1.2 y
    refine ⟨shift hd (d - r % d) j, ?_⟩
    change g.1.1 (shift hd r (shift hd (d - r % d) j)) = y
    rw [hshift_back, hj]
  have hmin' : minPer hd g' = d := by
    apply le_antisymm (minPer_le hd g' (isPeriod_self hd g'))
    calc d = minPer hd g.1.1 := g.2.symm
      _ ≤ minPer hd g' := by
        apply minPer_le hd g.1.1
        refine ⟨(minPer_spec hd g').1, fun j => ?_⟩
        set s := minPer hd g'
        have hs := (minPer_spec hd g').2
        have hcomm : ∀ x : Fin d, shift hd s (shift hd r x) = shift hd r (shift hd s x) :=
          fun x => by rw [← shift_add, ← shift_add, add_comm]
        calc g.1.1 (shift hd s j)
            = g.1.1 (shift hd s (shift hd r (shift hd (d - r % d) j))) := by rw [hshift_back]
          _ = g.1.1 (shift hd r (shift hd s (shift hd (d - r % d) j))) := by rw [hcomm]
          _ = g' (shift hd s (shift hd (d - r % d) j)) := rfl
          _ = g' (shift hd (d - r % d) j) := hs _
          _ = g.1.1 j := by change g.1.1 (shift hd r (shift hd (d - r % d) j)) = _; rw [hshift_back]
  ⟨⟨g', hg'⟩, hmin'⟩

private lemma shiftAper_zero {d k : ℕ} (hd : 0 < d) (g : Aper hd k) :
    shiftAper hd 0 g = g := by
  ext j
  simp [shiftAper, shift_zero]

private lemma shiftAper_add {d k : ℕ} (hd : 0 < d) (a b : ℕ) (g : Aper hd k) :
    shiftAper hd (a + b) g = shiftAper hd b (shiftAper hd a g) := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change g.1.1 (shift hd (a + b) j) = g.1.1 (shift hd a (shift hd b j))
  rw [← shift_add, add_comm b a]

private lemma shiftAper_mod {d k : ℕ} (hd : 0 < d) (a : ℕ) (g : Aper hd k) :
    shiftAper hd (a % d) g = shiftAper hd a g := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change g.1.1 (shift hd (a % d) j) = g.1.1 (shift hd a j)
  have hsh : shift hd (a % d) j = shift hd a j := by
    ext
    simp [shift, Nat.add_mod]
  rw [hsh]

private lemma dvd_card_aper {d k : ℕ} (hd : 0 < d) :
    d ∣ Fintype.card (Aper hd k) := by
  classical
  let s : Setoid (Aper hd k) :=
    { r := fun g₁ g₂ => ∃ r : Fin d, shiftAper hd r.val g₁ = g₂
      iseqv :=
        { refl := fun g => ⟨⟨0, hd⟩, shiftAper_zero hd g⟩
          symm := fun {g₁ g₂} ⟨r, hr⟩ => by
            refine ⟨⟨(d - r.val) % d, Nat.mod_lt _ hd⟩, ?_⟩
            rw [← hr, shiftAper_mod, ← shiftAper_add]
            have hsum : r.val + (d - r.val) = d := Nat.add_sub_of_le (le_of_lt r.isLt)
            rw [hsum, ← shiftAper_mod, Nat.mod_self, shiftAper_zero]
          trans := fun {g₁ g₂ g₃} ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => by
            refine ⟨⟨(r₁.val + r₂.val) % d, Nat.mod_lt _ hd⟩, ?_⟩
            rw [shiftAper_mod, shiftAper_add, hr₁, hr₂] } }
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Aper hd k)))
    (t := (Finset.univ : Finset (Quotient s)))
    (f := Quotient.mk s)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  have hclass : ∀ q : Quotient s,
      (Finset.univ.filter (fun g : Aper hd k => Quotient.mk s g = q)).card = d := by
    intro q
    induction q using Quotient.ind with
    | _ g =>
      let φ : Fin d → Aper hd k := fun r => shiftAper hd r.val g
      have hinj : Function.Injective φ := by
        intro r₁ r₂ heq
        wlog hle : r₁.val ≤ r₂.val generalizing r₁ r₂
        · exact (this heq.symm (le_of_not_ge hle)).symm
        by_contra hne
        have hlt : r₁.val < r₂.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        have hper : IsPeriod hd g.1.1 (r₂.val - r₁.val) := by
          refine ⟨by omega, fun j => ?_⟩
          have hstep : ∀ x : Fin d, g.1.1 (shift hd r₁.val x) = g.1.1 (shift hd r₂.val x) :=
            fun x => congrFun (congrArg (fun a : Aper hd k => a.1.1) heq) x
          have h1 := hstep (shift hd (d - r₁.val) j)
          have hl : shift hd r₁.val (shift hd (d - r₁.val) j) = j := by
            rw [← shift_add, Nat.sub_add_cancel (le_of_lt r₁.isLt), shift_self]
          have hr : shift hd r₂.val (shift hd (d - r₁.val) j) = shift hd (r₂.val - r₁.val) j := by
            rw [← shift_add]
            ext
            simp only [shift]
            have hadd : d - r₁.val + r₂.val = (r₂.val - r₁.val) + d := by omega
            rw [hadd, ← add_assoc, Nat.add_mod_right]
          rw [hl, hr] at h1
          exact h1.symm
        have := minPer_le hd g.1.1 hper
        rw [g.2] at this
        omega
      have himg : Finset.univ.image φ =
          Finset.univ.filter (fun g' : Aper hd k => Quotient.mk s g' = Quotient.mk s g) := by
        ext g'
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Quotient.eq]
        constructor
        · rintro ⟨r, rfl⟩
          exact s.symm ⟨r, rfl⟩
        · intro h
          exact s.symm h
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hfib]
  simp_rw [hclass, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  exact dvd_mul_left d _

private noncomputable def M_k (d k : ℕ) : ℕ :=
  if hd : 0 < d then Fintype.card (Aper hd k) / d else 0

private lemma mul_M_k {d k : ℕ} (hd : 0 < d) :
    d * M_k d k = Fintype.card (Aper hd k) := by
  simp only [M_k, dif_pos hd]
  exact Nat.mul_div_cancel' (dvd_card_aper hd)

private lemma M_k_eq_zero_of_lt {d k : ℕ} (h : d < k) : M_k d k = 0 := by
  unfold M_k
  split_ifs with hd
  · have : IsEmpty (Aper hd k) := ⟨fun ⟨⟨f, hf⟩, _⟩ => by
      have := Fintype.card_le_of_surjective f hf
      simp only [Fintype.card_fin] at this
      omega⟩
    rw [Fintype.card_eq_zero, Nat.zero_div]
  · rfl

private lemma card_surj_eq_sum_divisors {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Fintype.card (Surj m k) = ∑ d ∈ m.divisors, d * M_k d k := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Surj m k)))
    (t := m.divisors)
    (f := fun f : Surj m k => minPer hm f.1)
    (fun f _ => Nat.mem_divisors.mpr ⟨minPer_dvd hm f.1, Nat.ne_of_gt hm⟩)
  rw [Finset.card_univ] at hfib
  rw [hfib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
  rw [mul_M_k hdpos]
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (periodEquivAper hm hdpos hdvd)

private noncomputable def M (d : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 d, catalan (k - 1) * M_k d k

private lemma factorial_mul_coeff_F_eq_sum_divisors (F : PowerSeries ℚ) (hF : IsEgfA052886 F)
    {m : ℕ} (hm : 0 < m) :
    (m.factorial : ℚ) * coeff m F = ∑ d ∈ m.divisors, ((d * M d : ℕ) : ℚ) := by
  rw [factorial_mul_coeff_F F hF m]
  have hnat : ∑ k ∈ Icc 1 m, catalan (k - 1) * Fintype.card (Surj m k) =
      ∑ d ∈ m.divisors, d * M d := by
    simp_rw [card_surj_eq_sum_divisors hm, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hdm : d ≤ m := Nat.le_of_dvd hm hdvd
    have hmul : ∑ k ∈ Icc 1 m, catalan (k - 1) * (d * M_k d k) =
        d * ∑ k ∈ Icc 1 m, catalan (k - 1) * M_k d k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hmul]
    congr 1
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right hdm)
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    rw [M_k_eq_zero_of_lt (by omega), mul_zero]
  exact_mod_cast hnat

/-! ### Part 4: Euler transform in `PowerSeries ℤ` -/

private def geom (R : Type*) [CommRing R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

private lemma constantCoeff_geom (R : Type*) [CommRing R] (d : ℕ) :
    constantCoeff (geom R d) = 1 := by
  simp [geom]

private lemma coeff_geom_eq_zero_of_lt {R : Type*} [CommRing R] {d n : ℕ}
    (hn0 : 0 < n) (hnd : n < d) : coeff n (geom R d) = 0 := by
  simp only [geom, coeff_mk, ite_eq_right_iff]
  intro hdvd
  exact absurd (Nat.le_of_dvd hn0 hdvd) (not_le_of_gt hnd)

private lemma one_sub_X_pow_mul_geom (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    (1 - X ^ d) * geom R d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    have hne : n ≠ 0 := by omega
    rw [coeff_one, if_neg hne]
    simp only [geom, coeff_mk]
    have hdvd : d ∣ n ↔ d ∣ (n - d) := by
      constructor
      · intro h
        exact Nat.dvd_sub_self_right.mpr (Or.inl h)
      · intro h
        have := Nat.dvd_add h (dvd_refl d)
        rwa [Nat.sub_add_cancel hdn] at this
    by_cases h : d ∣ n
    · simp [h, hdvd.mp h]
    · simp [h, mt hdvd.mpr h]
  · rw [if_neg hdn, sub_zero]
    rcases n with _ | n
    · simp [geom]
    · rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
      exact coeff_geom_eq_zero_of_lt (Nat.succ_pos n) (by omega)

private lemma map_geom (d : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (geom ℤ d) = geom ℚ d := by
  ext n
  simp only [coeff_map, geom, coeff_mk]
  split_ifs <;> simp

private lemma derivative_mul_eq (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

private lemma derivative_X_pow_eq (d : ℕ) :
    derivative ℚ (X ^ d : PowerSeries ℚ) = C (d : ℚ) * X ^ (d - 1) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  rcases d with _ | d
  · simp
  · simp only [Nat.add_sub_cancel]
    by_cases h : n = d
    · subst h; simp
    · simp [h]

private lemma X_mul_derivative_geom {d : ℕ} (hd : 0 < d) :
    X * derivative ℚ (geom ℚ d) = C (d : ℚ) * X ^ d * (geom ℚ d) ^ 2 := by
  have h1 : (1 - X ^ d) * geom ℚ d = 1 := one_sub_X_pow_mul_geom ℚ hd
  have hderiv := congrArg (derivative ℚ) h1
  rw [derivative_mul_eq, Derivation.map_one_eq_zero, map_sub, Derivation.map_one_eq_zero,
    derivative_X_pow_eq, zero_sub] at hderiv
  have h2 : (1 - X ^ d) * derivative ℚ (geom ℚ d) =
      C (d : ℚ) * X ^ (d - 1) * geom ℚ d := by
    linear_combination hderiv
  have h3 := congrArg (fun p => X * geom ℚ d * p) h2
  have hX : (X : PowerSeries ℚ) * X ^ (d - 1) = X ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  calc X * derivative ℚ (geom ℚ d)
      = X * ((1 - X ^ d) * geom ℚ d) * derivative ℚ (geom ℚ d) := by rw [h1, mul_one]
    _ = X * geom ℚ d * ((1 - X ^ d) * derivative ℚ (geom ℚ d)) := by ring
    _ = X * geom ℚ d * (C (d : ℚ) * X ^ (d - 1) * geom ℚ d) := h3
    _ = C (d : ℚ) * (X * X ^ (d - 1)) * (geom ℚ d) ^ 2 := by ring
    _ = C (d : ℚ) * X ^ d * (geom ℚ d) ^ 2 := by rw [hX]

private lemma X_mul_derivative_geom_pow {d : ℕ} (hd : 0 < d) (m : ℕ) :
    X * derivative ℚ ((geom ℚ d) ^ m) =
      (geom ℚ d) ^ m * (C ((m * d : ℕ) : ℚ) * X ^ d * geom ℚ d) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, derivative_mul_eq, mul_add]
    have h1 : X * (derivative ℚ (geom ℚ d ^ m) * geom ℚ d) =
        (X * derivative ℚ (geom ℚ d ^ m)) * geom ℚ d := by ring
    have h2 : X * (geom ℚ d ^ m * derivative ℚ (geom ℚ d)) =
        geom ℚ d ^ m * (X * derivative ℚ (geom ℚ d)) := by ring
    rw [h1, h2, ih, X_mul_derivative_geom hd]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]
    ring

private noncomputable def B_trunc (R : Type*) [CommRing R] (N : ℕ) : PowerSeries R :=
  ∏ d ∈ Icc 1 N, (geom R d) ^ (M d)

private lemma map_B_trunc (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (B_trunc ℤ N) = B_trunc ℚ N := by
  simp only [B_trunc, map_prod, map_pow, map_geom]

private lemma constantCoeff_B_trunc (R : Type*) [CommRing R] (N : ℕ) :
    constantCoeff (B_trunc R N) = 1 := by
  simp [B_trunc, map_prod, map_pow, constantCoeff_geom]

private lemma coeff_pow_eq_zero_of_low {R : Type*} [CommRing R] {f : PowerSeries R} {n : ℕ}
    (h0 : constantCoeff f = 1) (hlow : ∀ k, 0 < k → k ≤ n → coeff k f = 0) :
    ∀ m, constantCoeff (f ^ m) = 1 ∧ ∀ k, 0 < k → k ≤ n → coeff k (f ^ m) = 0
  | 0 => ⟨by simp, fun k hk _ => by rw [pow_zero, coeff_one, if_neg (Nat.ne_of_gt hk)]⟩
  | m + 1 => by
    obtain ⟨ih0, ihlow⟩ := coeff_pow_eq_zero_of_low h0 hlow m
    refine ⟨by simp [pow_succ, ih0, h0], fun k hk hkn => ?_⟩
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum : p.1 + p.2 = k := by simpa using hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · have h2 : 0 < p.2 := by omega
      rw [hlow p.2 h2 (by omega), mul_zero]
    · rw [ihlow p.1 h1 (by omega), zero_mul]

private lemma coeff_mul_eq_of_low {R : Type*} [CommRing R] {g f : PowerSeries R} {n : ℕ}
    (h0 : constantCoeff f = 1) (hlow : ∀ k, 0 < k → k ≤ n → coeff k f = 0) :
    coeff n (g * f) = coeff n g := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · rw [coeff_zero_eq_constantCoeff, h0, mul_one]
  · intro p hp hne
    have hsum : p.1 + p.2 = n := by simpa using hp
    have hp2 : 0 < p.2 := by
      rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · exfalso; apply hne; ext <;> omega
      · exact h2
    rw [hlow p.2 hp2 (by omega), mul_zero]
  · intro h
    exfalso
    exact h (by simp)

private lemma coeff_B_trunc_eq {R : Type*} [CommRing R] {n N : ℕ} (h : n ≤ N) :
    coeff n (B_trunc R N) = coeff n (B_trunc R n) := by
  induction N with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ N ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hN : n ≤ N := by omega
      rw [B_trunc, Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have hpow := coeff_pow_eq_zero_of_low (n := n)
        (constantCoeff_geom R (N + 1))
        (fun k hk hkn => coeff_geom_eq_zero_of_lt hk (by omega))
        (M (N + 1))
      rw [coeff_mul_eq_of_low hpow.1 hpow.2]
      exact ih hN

private noncomputable def B : PowerSeries ℤ :=
  PowerSeries.mk fun n => coeff n (B_trunc ℤ n)

private noncomputable def B_Q : PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ) B

private lemma coeff_B_Q_eq {n N : ℕ} (h : n ≤ N) :
    coeff n B_Q = coeff n (B_trunc ℚ N) := by
  rw [B_Q, coeff_map, B, coeff_mk, ← coeff_B_trunc_eq h, ← coeff_map, map_B_trunc]

private lemma X_mul_derivative_B_trunc (N : ℕ) :
    X * derivative ℚ (B_trunc ℚ N) =
      B_trunc ℚ N * ∑ d ∈ Icc 1 N, C ((M d * d : ℕ) : ℚ) * X ^ d * geom ℚ d := by
  have hgen : ∀ s : Finset ℕ, (∀ d ∈ s, 0 < d) →
      X * derivative ℚ (∏ d ∈ s, (geom ℚ d) ^ (M d)) =
        (∏ d ∈ s, (geom ℚ d) ^ (M d)) *
          ∑ d ∈ s, C ((M d * d : ℕ) : ℚ) * X ^ d * geom ℚ d := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul_eq, mul_add]
      have ha_pos : 0 < a := hs a (Finset.mem_insert_self a s)
      have hs_pos : ∀ d ∈ s, 0 < d := fun d hd => hs d (Finset.mem_insert_of_mem hd)
      have h1 : X * (derivative ℚ (geom ℚ a ^ M a) * ∏ d ∈ s, geom ℚ d ^ M d) =
          (X * derivative ℚ (geom ℚ a ^ M a)) * ∏ d ∈ s, geom ℚ d ^ M d := by ring
      have h2 : X * (geom ℚ a ^ M a * derivative ℚ (∏ d ∈ s, geom ℚ d ^ M d)) =
          geom ℚ a ^ M a * (X * derivative ℚ (∏ d ∈ s, geom ℚ d ^ M d)) := by ring
      rw [h1, h2, X_mul_derivative_geom_pow ha_pos (M a), ih hs_pos]
      ring
  exact hgen (Icc 1 N) (fun d hd => (Finset.mem_Icc.mp hd).1)

private lemma coeff_X_mul_derivative (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

private lemma isGf_B_Q (F : PowerSeries ℚ) (hF : IsEgfA052886 F) : IsGf F B_Q := by
  constructor
  · rw [← coeff_zero_eq_constantCoeff, coeff_B_Q_eq (le_refl 0),
      coeff_zero_eq_constantCoeff, constantCoeff_B_trunc]
  · ext N
    rw [coeff_X_mul_derivative, coeff_B_Q_eq (le_refl N), ← coeff_X_mul_derivative,
      X_mul_derivative_B_trunc N, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hsum : p.1 + p.2 = N := by simpa using hp
    rw [coeff_B_Q_eq (by omega : p.1 ≤ N)]
    congr 1
    rw [coeff_mk, map_sum]
    rcases Nat.eq_zero_or_pos p.2 with h2 | h2
    · rw [h2, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff, hF.1]
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_Icc] at hd
      simp [Nat.ne_of_gt hd.1]
    · rw [factorial_mul_coeff_F_eq_sum_divisors F hF h2]
      have hterm : ∀ d ∈ Icc 1 N,
          coeff p.2 (C ((M d * d : ℕ) : ℚ) * X ^ d * geom ℚ d) =
            if d ∣ p.2 then ((d * M d : ℕ) : ℚ) else 0 := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        by_cases hdp : d ≤ p.2
        · rw [if_pos hdp]
          simp only [geom, coeff_mk]
          have hdvd : d ∣ (p.2 - d) ↔ d ∣ p.2 := by
            constructor
            · intro h
              have := Nat.dvd_add h (dvd_refl d)
              rwa [Nat.sub_add_cancel hdp] at this
            · exact fun h => Nat.dvd_sub_self_right.mpr (Or.inl h)
          by_cases h : d ∣ p.2
          · rw [if_pos (hdvd.mpr h), if_pos h, mul_one, mul_comm (M d) d]
          · rw [if_neg (mt hdvd.mp h), if_neg h, mul_zero]
        · rw [if_neg hdp, mul_zero]
          have hndvd : ¬ d ∣ p.2 := fun h => hdp (Nat.le_of_dvd h2 h)
          rw [if_neg hndvd]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · intro ⟨⟨hd1, _⟩, hdvd⟩
        exact ⟨hdvd, Nat.ne_of_gt h2⟩
      · intro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd h2, le_trans (Nat.le_of_dvd h2 hdvd) (by omega)⟩, hdvd⟩

private lemma isGf_unique {F A₁ A₂ : PowerSeries ℚ} (hF : IsEgfA052886 F)
    (h1 : IsGf F A₁) (h2 : IsGf F A₂) : A₁ = A₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [coeff_zero_eq_constantCoeff, h1.1, h2.1]
    · have heq1 := congrArg (coeff (n + 1)) h1.2
      have heq2 := congrArg (coeff (n + 1)) h2.2
      rw [coeff_X_mul_derivative] at heq1 heq2
      have hmul :
          coeff (n + 1) (A₁ * PowerSeries.mk (fun k => (k.factorial : ℚ) * coeff k F)) =
          coeff (n + 1) (A₂ * PowerSeries.mk (fun k => (k.factorial : ℚ) * coeff k F)) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hsum : p.1 + p.2 = n + 1 := by simpa using hp
        rcases Nat.eq_zero_or_pos p.2 with h2z | h2p
        · rw [h2z, coeff_mk, Nat.factorial_zero, Nat.cast_one, one_mul,
            coeff_zero_eq_constantCoeff, hF.1, mul_zero, mul_zero]
        · rw [ih p.1 (by omega)]
      have hmul_eq : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) A₁ =
          ((n + 1 : ℕ) : ℚ) * coeff (n + 1) A₂ := by
        rw [heq1, heq2, hmul]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hmul_eq

end OMA.Proof_oeis_a293379

theorem OMA.solution : type_of% @OMA.S_oeis_a293379.main := by
  intro F A hF hA n
  have hAB : A = OMA.Proof_oeis_a293379.B_Q :=
    OMA.Proof_oeis_a293379.isGf_unique hF hA (OMA.Proof_oeis_a293379.isGf_B_Q F hF)
  refine ⟨PowerSeries.coeff n OMA.Proof_oeis_a293379.B, ?_⟩
  rw [hAB, OMA.Proof_oeis_a293379.B_Q, PowerSeries.coeff_map]
  rfl
