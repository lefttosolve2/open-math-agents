import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Bombieri–Vinogradov character orthogonality and conductor reduction

Proves `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1`:
expanding `ψ(t; q, a) - ψ(t) / φ(q)` via Dirichlet character orthogonality, passing each
nonprincipal character `χ mod q` to its primitive character `χ₀ mod d` (`d ∣ q`), bounding
the non-coprime prime-power error by `log q · log x / log 2` via `∑_{d ∣ q^{⌊log₂ x⌋}} Λ(d)`,
and summing over `q ≤ Q` via `φ(d m) ≥ φ(d) φ(m)`, `m ≤ φ(m) τ(m)`, and `∑ τ(m)/m ≤ (1 + log Q)²`.
-/

namespace BVCharRed

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable def psiChar (y d : ℕ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)

noncomputable def maxPsi (x d : ℕ) (χ : DirichletCharacter ℂ d) : ℝ :=
  (range (x + 1)).sup' (by simp) (fun y => ‖psiChar y d χ‖)

open scoped Classical in
noncomputable def primSum (x d : ℕ) : ℝ :=
  ∑ χ ∈ ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
    maxPsi x d χ

lemma maxPsi_nonneg (x d : ℕ) (χ : DirichletCharacter ℂ d) : 0 ≤ maxPsi x d χ :=
  (norm_nonneg (psiChar 0 d χ)).trans
    (Finset.le_sup' (f := fun y => ‖psiChar y d χ‖) (Finset.mem_range.mpr (Nat.succ_pos x)))

lemma primSum_nonneg (x d : ℕ) : 0 ≤ primSum x d :=
  Finset.sum_nonneg fun χ _ => maxPsi_nonneg x d χ

lemma nonCoprime_vonMangoldt_le {q t x : ℕ} (hq : 0 < q) (htx : t ≤ x) (hx : 2 < x) :
    ∑ n ∈ (Icc 1 t).filter (fun n => ¬ Nat.Coprime n q), Λ n ≤
      Real.log q * Real.log x / Real.log 2 := by
  classical
  let s := (Icc 1 t).filter (fun n => ¬ Nat.Coprime n q)
  have hsub : s.filter (fun n => Λ n ≠ 0) ⊆ (q ^ Nat.log 2 x).divisors := by
    intro n hn
    simp only [s, mem_filter, mem_Icc, Nat.mem_divisors] at hn ⊢
    obtain ⟨⟨⟨_, hnt⟩, hnc⟩, hne⟩ := hn
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hne)
    have hpd : p ∣ q := by
      by_contra hnd; exact hnc ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hklog : k ≤ Nat.log 2 x :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans (hnt.trans htx))
    exact ⟨pow_dvd_pow_of_dvd_of_le hpd hklog, pow_ne_zero _ hq.ne'⟩
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogk : (Nat.log 2 x : ℝ) ≤ Real.log x / Real.log 2 := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    exact (le_div_iff₀ hlog2).mpr (by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow)
  calc ∑ n ∈ s, Λ n
      = ∑ n ∈ s.filter (fun n => Λ n ≠ 0), Λ n := (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ n ∈ (q ^ Nat.log 2 x).divisors, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ = Real.log ((q ^ Nat.log 2 x : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : ℝ) * Real.log q := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (Real.log x / Real.log 2) * Real.log q :=
        mul_le_mul_of_nonneg_right hlogk (Real.log_natCast_nonneg q)
    _ = Real.log q * Real.log x / Real.log 2 := by ring

lemma norm_psiChar_sub_primitive_le {q t : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖psiChar t q χ - psiChar t χ.conductor χ.primitiveCharacter‖ ≤
      ∑ n ∈ (Icc 1 t).filter (fun n => ¬ Nat.Coprime n q), Λ n := by
  classical
  unfold psiChar
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← mul_sub]
  by_cases h : Nat.Coprime n q
  · have hnat : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
      simpa only [Int.cast_natCast] using
        χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    simp [h, hnat]
  · have hz : χ (n : ZMod q) = 0 :=
      χ.map_nonunit fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu)
    rw [if_pos h, hz, zero_sub, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)

open scoped Classical in
lemma sum_primitive_maxPsi_le (q x : ℕ) [NeZero q] :
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        maxPsi x χ.conductor χ.primitiveCharacter ≤
      ∑ d ∈ q.divisors, primSum x d := by
  let S : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    q.divisors.sigma fun d =>
      (Finset.univ.filter fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive).erase 1
  let f : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  have hinj : Set.InjOn f (Finset.univ.erase (1 : DirichletCharacter ℂ q) : Set _) := by
    intro χ₁ _ χ₂ _ h
    have hstep : ∀ (p₁ p₂ : Σ d : ℕ, DirichletCharacter ℂ d)
        (h₁ : p₁.1 ∣ q) (h₂ : p₂.1 ∣ q), p₁ = p₂ →
        DirichletCharacter.changeLevel h₁ p₁.2 = DirichletCharacter.changeLevel h₂ p₂.2 := by
      rintro p _ h₁ h₂ rfl; rfl
    have heq := hstep (f χ₁) (f χ₂) χ₁.conductor_dvd_level χ₂.conductor_dvd_level h
    rwa [DirichletCharacter.changeLevel_primitiveCharacter,
      DirichletCharacter.changeLevel_primitiveCharacter] at heq
  have hsub : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).image f ⊆ S := by
    intro p hp
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩,
      Finset.mem_erase.mpr ⟨fun h1 => (Finset.mem_erase.mp hχ).1 (by
        dsimp only [f] at h1
        rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩⟩
  calc _ = ∑ p ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).image f, maxPsi x p.1 p.2 :=
        (Finset.sum_image (f := fun p : Σ d, DirichletCharacter ℂ d => maxPsi x p.1 p.2) hinj).symm
    _ ≤ ∑ p ∈ S, maxPsi x p.1 p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => maxPsi_nonneg x p.1 p.2
    _ = ∑ d ∈ q.divisors, primSum x d := by rw [Finset.sum_sigma]; rfl

open scoped Classical in
lemma pointwise_bound {q t x : ℕ} (hq : 1 ≤ q) (htx : t ≤ x) (hx : 2 < x) (a : (ZMod q)ˣ) :
    |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) -
        1 / (q.totient : ℝ)) * (Λ n : ℝ)| ≤
      (∑ d ∈ q.divisors, primSum x d) / (q.totient : ℝ) +
        Real.log q * Real.log x / Real.log 2 := by
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  have hφpos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hφcancel : (q.totient : ℂ) * (1 / (q.totient : ℂ)) = 1 := by
    rw [one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq0).ne')]
  let E : ℝ := Real.log q * Real.log x / Real.log 2
  have hE : ∑ n ∈ (Icc 1 t).filter (fun n => ¬ Nat.Coprime n q), Λ n ≤ E :=
    nonCoprime_vonMangoldt_le hq0 htx hx
  let D : ℝ := ∑ n ∈ Icc 1 t,
    ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)) * (Λ n : ℝ)
  have h1a : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
    rw [ZMod.inv_coe_unit]; exact MulChar.one_apply_coe a⁻¹
  have hident : (((q.totient : ℝ) * D : ℝ) : ℂ) =
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), χ (a : ZMod q)⁻¹ * psiChar t q χ) -
      (∑ n ∈ Icc 1 t, (Λ n : ℂ) - psiChar t q 1) := by
    have hlhs : (((q.totient : ℝ) * D : ℝ) : ℂ) =
        ∑ n ∈ Icc 1 t, ((if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) - 1) *
          (Λ n : ℂ) := by
      dsimp only [D]
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hna : (n : ZMod q) = (a : ZMod q)
      · rw [if_pos hna, if_pos hna.symm]; push_cast; linear_combination (-(Λ n : ℂ)) * hφcancel
      · rw [if_neg hna, if_neg (Ne.symm hna)]; push_cast; linear_combination (-(Λ n : ℂ)) * hφcancel
    rw [hlhs]
    have hterm : ∀ n ∈ Icc 1 t,
        ((if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) - 1) * (Λ n : ℂ) =
          (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q))) -
          ((Λ n : ℂ) - (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) := by
      intro n _
      have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (n : ZMod q)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
        h1a, one_mul] at horth
      have hre : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (a : ZMod q)⁻¹ * χ (n : ZMod q) * (Λ n : ℂ)) =
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [← horth, add_sub_right_comm, add_mul, Finset.sum_mul, hre]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun χ _ => by rw [psiChar, Finset.mul_sum]
  have hnonprinc :
      ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), χ (a : ZMod q)⁻¹ * psiChar t q χ‖ ≤
        (∑ d ∈ q.divisors, primSum x d) +
          ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * E := by
    calc _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            ‖χ (a : ZMod q)⁻¹ * psiChar t q χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            (maxPsi x χ.conductor χ.primitiveCharacter + E) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
          exact (norm_le_norm_add_norm_sub' (psiChar t q χ)
            (psiChar t χ.conductor χ.primitiveCharacter)).trans (add_le_add
              (Finset.le_sup' (f := fun y => ‖psiChar y χ.conductor χ.primitiveCharacter‖)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le htx)))
              ((norm_psiChar_sub_primitive_le χ).trans hE))
      _ = (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            maxPsi x χ.conductor χ.primitiveCharacter) +
          ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * E := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (sum_primitive_maxPsi_le q x) le_rfl
  have hprinc : ‖∑ n ∈ Icc 1 t, (Λ n : ℂ) - psiChar t q 1‖ ≤ E := by
    unfold psiChar
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Icc 1 t, ((Λ n : ℂ) - (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q))‖
        ≤ ∑ n ∈ Icc 1 t, ‖(Λ n : ℂ) - (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 t, if ¬ Nat.Coprime n q then Λ n else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases h : Nat.Coprime n q
          · simp [h, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)]
          · have h0 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 0 :=
              (1 : DirichletCharacter ℂ q).map_nonunit fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu)
            rw [if_pos h, h0, mul_zero, sub_zero, Complex.norm_real,
              Real.norm_of_nonneg vonMangoldt_nonneg]
      _ = ∑ n ∈ (Icc 1 t).filter (fun n => ¬ Nat.Coprime n q), Λ n := (Finset.sum_filter ..).symm
      _ ≤ E := hE
  have hcard : ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) + 1 = (q.totient : ℝ) := by
    have h1 : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card + 1 = q.totient := by
      rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    exact_mod_cast h1
  have hmul_le : (q.totient : ℝ) * |D| ≤ (∑ d ∈ q.divisors, primSum x d) + (q.totient : ℝ) * E := by
    calc (q.totient : ℝ) * |D|
        = ‖(((q.totient : ℝ) * D : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφpos]
      _ ≤ ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), χ (a : ZMod q)⁻¹ * psiChar t q χ‖ +
          ‖∑ n ∈ Icc 1 t, (Λ n : ℂ) - psiChar t q 1‖ := by rw [hident]; exact norm_sub_le _ _
      _ ≤ ((∑ d ∈ q.divisors, primSum x d) +
            ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * E) + E :=
          add_le_add hnonprinc hprinc
      _ = (∑ d ∈ q.divisors, primSum x d) + (q.totient : ℝ) * E := by rw [← hcard]; ring
  have hdiv : |D| ≤ ((∑ d ∈ q.divisors, primSum x d) + (q.totient : ℝ) * E) / (q.totient : ℝ) :=
    (le_div_iff₀ hφpos).mpr (by rw [mul_comm]; exact hmul_le)
  rwa [add_div, mul_div_cancel_left₀ _ hφpos.ne'] at hdiv

lemma sum_sigma_divisors_le (Q : ℕ) (h g : ℕ → ℕ → ℝ)
    (hbound : ∀ q ∈ Icc 1 Q, ∀ d ∈ q.divisors, h q d ≤ g d (q / d))
    (hnn : ∀ a ∈ Icc 1 Q, ∀ b ∈ Icc 1 Q, 0 ≤ g a b) :
    ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, h q d ≤ ∑ a ∈ Icc 1 Q, ∑ b ∈ Icc 1 Q, g a b := by
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hinj : Set.InjOn f ((Icc 1 Q).sigma Nat.divisors : Set _) := by
    intro p hp q hq heq
    have h1 : p.2 = q.2 := congrArg Prod.fst heq
    have h2 : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd heq
    have hp1 : p.1 = q.1 := by
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2),
        ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hq).2), h2, h1]
    exact Sigma.ext hp1 (heq_of_eq h1)
  have hsub : ((Icc 1 Q).sigma Nat.divisors).image f ⊆ (Icc 1 Q).product (Icc 1 Q) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
    have hdp := Nat.pos_of_mem_divisors hp2
    have hdle := Nat.le_of_dvd (by have := (mem_Icc.mp hp1).1; omega) (Nat.dvd_of_mem_divisors hp2)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hdp, hdle.trans (mem_Icc.mp hp1).2⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdle hdp, (Nat.div_le_self p.1 p.2).trans (mem_Icc.mp hp1).2⟩⟩
  calc ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, h q d
      = ∑ p ∈ (Icc 1 Q).sigma Nat.divisors, h p.1 p.2 :=
          (Finset.sum_sigma (Icc 1 Q) Nat.divisors (fun p => h p.1 p.2)).symm
    _ ≤ ∑ p ∈ (Icc 1 Q).sigma Nat.divisors, g (f p).1 (f p).2 :=
        Finset.sum_le_sum fun p hp => hbound p.1 (mem_sigma.mp hp).1 p.2 (mem_sigma.mp hp).2
    _ = ∑ z ∈ ((Icc 1 Q).sigma Nat.divisors).image f, g z.1 z.2 :=
        (Finset.sum_image (f := fun z : ℕ × ℕ => g z.1 z.2) hinj).symm
    _ ≤ ∑ z ∈ (Icc 1 Q).product (Icc 1 Q), g z.1 z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ =>
          hnn z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2
    _ = ∑ a ∈ Icc 1 Q, ∑ b ∈ Icc 1 Q, g a b := Finset.sum_product ..

lemma sum_divisor_card_div_le (Q : ℕ) :
    ∑ m ∈ Icc 1 Q, (m.divisors.card : ℝ) / (m : ℝ) ≤ (1 + Real.log Q) ^ 2 := by
  have hharm : ∑ k ∈ Icc 1 Q, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log Q := by
    have heq : ∑ k ∈ Icc 1 Q, (1 : ℝ) / (k : ℝ) = (harmonic Q : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    rw [heq]; exact harmonic_le_one_add_log Q
  calc ∑ m ∈ Icc 1 Q, (m.divisors.card : ℝ) / (m : ℝ)
      = ∑ m ∈ Icc 1 Q, ∑ _d ∈ m.divisors, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_congr rfl fun m _ => by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ Icc 1 Q, ∑ b ∈ Icc 1 Q, (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
        refine sum_sigma_divisors_le Q _ _ (fun q _ d hd => ?_) (fun _ _ _ _ => by positivity)
        rw [one_div_mul_one_div, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = (∑ k ∈ Icc 1 Q, (1 : ℝ) / (k : ℝ)) ^ 2 := by rw [← Finset.sum_mul_sum, sq]
    _ ≤ (1 + Real.log Q) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm 2

lemma sum_divisors_primSum_le (x Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, primSum x d) / (q.totient : ℝ) ≤
      (1 + Real.log Q) ^ 2 * ∑ d ∈ Icc 1 Q, primSum x d / (d.totient : ℝ) := by
  have hstep : ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, primSum x d) / (q.totient : ℝ) ≤
      ∑ d ∈ Icc 1 Q, ∑ m ∈ Icc 1 Q,
        (primSum x d / (d.totient : ℝ)) * ((m.divisors.card : ℝ) / (m : ℝ)) := by
    simp_rw [Finset.sum_div]
    refine sum_sigma_divisors_le Q _ _ (fun q hq d hd => ?_)
      (fun d _ m _ => mul_nonneg (div_nonneg (primSum_nonneg x d) (Nat.cast_nonneg _)) (by positivity))
    set m := q / d
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdp := Nat.pos_of_mem_divisors hd
    have hqp : 0 < q := by have := (mem_Icc.mp hq).1; omega
    have hmp : 0 < m := Nat.div_pos (Nat.le_of_dvd hqp hdvd) hdp
    have hdm : d * m = q := Nat.mul_div_cancel' hdvd
    have hsup : d.totient * m.totient ≤ q.totient := hdm ▸ Nat.totient_super_multiplicative d m
    have hmtot : m ≤ m.totient * m.divisors.card := by
      calc m = ∑ k ∈ m.divisors, k.totient := (Nat.sum_totient m).symm
        _ ≤ ∑ _k ∈ m.divisors, m.totient := Finset.sum_le_sum fun k hk =>
              Nat.le_of_dvd (Nat.totient_pos.mpr hmp)
                (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hk))
        _ = m.totient * m.divisors.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    have hdφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdp)
    have hmφ : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hmp)
    have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hmp
    have h1 : (1 : ℝ) / (q.totient : ℝ) ≤ 1 / ((d.totient : ℝ) * (m.totient : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hdφ hmφ) (by exact_mod_cast hsup)
    have h2 : (1 : ℝ) / (m.totient : ℝ) ≤ (m.divisors.card : ℝ) / (m : ℝ) :=
      (div_le_iff₀ hmφ).mpr (by
        rw [show (m.divisors.card : ℝ) / (m : ℝ) * (m.totient : ℝ) =
            ((m.totient : ℝ) * (m.divisors.card : ℝ)) / (m : ℝ) by ring,
          le_div_iff₀ hmr, one_mul]
        exact_mod_cast hmtot)
    have hinv : (1 : ℝ) / (q.totient : ℝ) ≤
        (1 / (d.totient : ℝ)) * ((m.divisors.card : ℝ) / (m : ℝ)) :=
      calc (1 : ℝ) / (q.totient : ℝ)
          ≤ 1 / ((d.totient : ℝ) * (m.totient : ℝ)) := h1
        _ = (1 / (d.totient : ℝ)) * (1 / (m.totient : ℝ)) := (one_div_mul_one_div ..).symm
        _ ≤ (1 / (d.totient : ℝ)) * ((m.divisors.card : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc primSum x d / (q.totient : ℝ)
        = primSum x d * (1 / (q.totient : ℝ)) := by ring
      _ ≤ primSum x d * ((1 / (d.totient : ℝ)) * ((m.divisors.card : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv (primSum_nonneg x d)
      _ = (primSum x d / (d.totient : ℝ)) * ((m.divisors.card : ℝ) / (m : ℝ)) := by ring
  calc _ ≤ (∑ d ∈ Icc 1 Q, primSum x d / (d.totient : ℝ)) *
          (∑ m ∈ Icc 1 Q, (m.divisors.card : ℝ) / (m : ℝ)) := by rw [Finset.sum_mul_sum]; exact hstep
    _ ≤ (∑ d ∈ Icc 1 Q, primSum x d / (d.totient : ℝ)) * (1 + Real.log Q) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divisor_card_div_le Q)
          (Finset.sum_nonneg fun d _ => div_nonneg (primSum_nonneg x d) (Nat.cast_nonneg _))
    _ = (1 + Real.log Q) ^ 2 * ∑ d ∈ Icc 1 Q, primSum x d / (d.totient : ℝ) := mul_comm _ _

lemma sum_log_bound (Q x : ℕ) :
    ∑ q ∈ Icc 1 Q, Real.log q * Real.log x / Real.log 2 ≤
      (Q : ℝ) * Real.log Q * Real.log x / Real.log 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  calc ∑ q ∈ Icc 1 Q, Real.log q * Real.log x / Real.log 2
      ≤ ∑ _q ∈ Icc 1 Q, Real.log Q * Real.log x / Real.log 2 :=
        Finset.sum_le_sum fun q hq =>
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hq).1)
              (Nat.cast_le.mpr (mem_Icc.mp hq).2)) hlogx) hlog2.le
    _ = (Q : ℝ) * Real.log Q * Real.log x / Real.log 2 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

end BVCharRed

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro x Q hx
  refine ⟨fun q => (∑ d ∈ q.divisors, BVCharRed.primSum x d) / (q.totient : ℝ) +
      Real.log q * Real.log x / Real.log 2, ?_, ?_⟩
  · intro q hq a t ht
    exact BVCharRed.pointwise_bound (Finset.mem_Icc.mp hq).1 ht hx a
  · rw [Finset.sum_add_distrib]
    refine (add_le_add (BVCharRed.sum_divisors_primSum_le x Q) (BVCharRed.sum_log_bound Q x)).trans_eq ?_
    congr 1
