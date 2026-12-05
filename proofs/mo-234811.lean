import OMAStatements.S_mo_234811
import Mathlib

/-!
# Proof of OMA.S_mo_234811.main

We establish both parts of `OMA.S_mo_234811.main`:

1. Upper bound: by double-counting `(j, S)` with `j ∈ S` and projecting modulo
   each nonzero column `v = Gᵀ j` (induction on the dimension `k`), combined
   with a tangent-line upper bound for `x ↦ x * (1 - x)^(k - 1)` on `[0, 1]`
   around `1 / (2^k - 1)`.
2. Sharpness when `(2^k - 1) ∣ n`: repeating every nonzero vector of `(ZMod 2)^k`
   uniformly `q = n / (2^k - 1)` times yields rank `k` and `pgBases k * q^k`
   information sets.
-/

namespace OMA.P_mo_234811

open scoped BigOperators
open Classical

private lemma two_pow_sub_one_ge (k : ℕ) (hk : 2 ≤ k) : k ≤ 2 ^ k - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
      rcases le_or_gt 2 m with hm | hm
      · have h1 := ih hm
        have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hs : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      · have hm1 : m = 1 := by omega
        subst hm1
        decide

private lemma tangent_ineq_unit (k : ℕ) (hk : 2 ≤ k) {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let m : ℝ := (2 : ℝ) ^ k - 1
    let a : ℝ := 1 - 1 / m
    let q : ℝ → ℝ := fun t => t ^ (k - 2) * ((k : ℝ) * t - ((k : ℝ) - 1))
    x * (1 - x) ^ (k - 1) ≤ (1 / m) * a ^ (k - 1) + q a * (x - 1 / m) := by
  intro m a q
  have hmk_nat : k ≤ 2 ^ k - 1 := two_pow_sub_one_ge k hk
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_ge_k : (k : ℝ) ≤ m := by
    have h1 : (k : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hmk_nat
    have h2 : ((2 ^ k - 1 : ℕ) : ℝ) = m := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      simp [m]
    linarith
  have hm_pos : 0 < m := by linarith
  have ha0 : 0 ≤ a := by
    dsimp [a]
    rw [sub_nonneg, div_le_one hm_pos]
    linarith
  have hka_eq : (k : ℝ) * a - ((k : ℝ) - 1) = 1 - (k : ℝ) / m := by
    dsimp [a]
    rw [mul_sub, mul_one, mul_one_div]
    ring
  have hka_nonneg : 0 ≤ (k : ℝ) * a - ((k : ℝ) - 1) := by
    have hk_div : (k : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hm_ge_k
    linarith
  have hqa_nonneg : 0 ≤ q a := by
    dsimp [q]
    exact mul_nonneg (pow_nonneg ha0 _) hka_nonneg
  let h : ℝ → ℝ := fun t => (1 - a) * a ^ (k - 1) + q a * (a - t) - (1 - t) * t ^ (k - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt h (q t - q a) t := by
    intro t
    have h1 : HasDerivAt (fun _ : ℝ => (1 - a) * a ^ (k - 1)) 0 t := hasDerivAt_const t _
    have h2 : HasDerivAt (fun s : ℝ => q a * (a - s)) (-q a) t := by
      have hs : HasDerivAt (fun s : ℝ => a - s) (0 - 1) t :=
        (hasDerivAt_const t a).sub (hasDerivAt_id t)
      simpa using hs.const_mul (q a)
    have h3 : HasDerivAt (fun s : ℝ => (1 - s) * s ^ (k - 1)) (-q t) t := by
      have hs1 : HasDerivAt (fun s : ℝ => s ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * t ^ (k - 2)) t := by
        simpa [show k - 1 - 1 = k - 2 by omega] using hasDerivAt_pow (k - 1) t
      have hs2 : HasDerivAt (fun s : ℝ => s ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
      have heq : (fun s : ℝ => (1 - s) * s ^ (k - 1)) = (fun s : ℝ => s ^ (k - 1) - s ^ k) := by
        funext s
        have hpow : s ^ k = s * s ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [hpow]
        ring
      rw [heq]
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpow2 : t ^ (k - 1) = t ^ (k - 2) * t := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      have hderiv_eq : ((k - 1 : ℕ) : ℝ) * t ^ (k - 2) - (k : ℝ) * t ^ (k - 1) = -q t := by
        dsimp [q]
        rw [hcast, hpow2]
        ring
      exact hderiv_eq ▸ (hs1.sub hs2)
    have hd_eq : (0 + -q a) - -q t = q t - q a := by ring
    exact hd_eq ▸ ((h1.add h2).sub h3)
  have hcont : Continuous h := by
    dsimp [h]
    fun_prop
  have ha_val : h a = 0 := by
    dsimp [h]
    ring
  have hu_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ h u := by
    intro u hu0
    rcases lt_trichotomy u a with hua | rfl | hau
    · obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope h (fun t => q t - q a) hua hcont.continuousOn
          (fun t _ => hderiv t)
      have hc0 : 0 ≤ c := le_trans hu0 hc.1.le
      have hca : c ≤ a := hc.2.le
      have hqc : q c ≤ q a := by
        by_cases hsign : (k : ℝ) * c ≤ (k : ℝ) - 1
        · have hneg : q c ≤ 0 := by
            dsimp [q]
            exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hc0 _) (by linarith)
          exact le_trans hneg hqa_nonneg
        · have hsign' : (k : ℝ) - 1 < (k : ℝ) * c := not_le.mp hsign
          dsimp [q]
          exact mul_le_mul (pow_le_pow_left₀ hc0 hca _) (by nlinarith) (by linarith)
            (pow_nonneg ha0 _)
      have hdiv : (h a - h u) / (a - u) ≤ 0 := by
        rw [← hslope]
        linarith
      have hsub : 0 < a - u := sub_pos.mpr hua
      have hmul : (h a - h u) / (a - u) * (a - u) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdiv hsub.le
      rw [div_mul_cancel₀ _ hsub.ne'] at hmul
      linarith
    · rw [ha_val]
    · obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope h (fun t => q t - q a) hau hcont.continuousOn
          (fun t _ => hderiv t)
      have hca : a ≤ c := hc.1.le
      have hqc : q a ≤ q c := by
        dsimp [q]
        exact mul_le_mul (pow_le_pow_left₀ ha0 hca _) (by nlinarith) hka_nonneg
          (pow_nonneg (le_trans ha0 hca) _)
      have hdiv : 0 ≤ (h u - h a) / (u - a) := by
        rw [← hslope]
        linarith
      have hsub : 0 < u - a := sub_pos.mpr hau
      have hmul : 0 ≤ (h u - h a) / (u - a) * (u - a) :=
        mul_nonneg hdiv hsub.le
      rw [div_mul_cancel₀ _ hsub.ne'] at hmul
      linarith
  have h1x := hu_nonneg (1 - x) (by linarith)
  dsimp [h] at h1x
  have ha_sub : 1 - a = 1 / m := by dsimp [a]; ring
  have hdiff : a - (1 - x) = x - 1 / m := by dsimp [a]; ring
  have hx_sub : 1 - (1 - x) = x := by ring
  rw [ha_sub, hdiff, hx_sub] at h1x
  linarith

private lemma sum_mul_sub_pow_le {α : Type*} (k : ℕ) (hk : 2 ≤ k) (s : Finset α)
    (hs : s.card = 2 ^ k - 1) (c : α → ℝ) (hc0 : ∀ v ∈ s, 0 ≤ c v) {N : ℝ} (hN : 0 < N)
    (hsum : ∑ v ∈ s, c v = N) :
    ∑ v ∈ s, c v * (N - c v) ^ (k - 1) ≤ N ^ k * (1 - 1 / ((2 : ℝ) ^ k - 1)) ^ (k - 1) := by
  let m : ℝ := (2 : ℝ) ^ k - 1
  let a : ℝ := 1 - 1 / m
  let q : ℝ → ℝ := fun t => t ^ (k - 2) * ((k : ℝ) * t - ((k : ℝ) - 1))
  have hm_real : (s.card : ℝ) = m := by
    rw [hs, Nat.cast_sub Nat.one_le_two_pow]
    simp [m]
  have hm_pos : 0 < m := by
    have hmk : 2 ≤ 2 ^ k - 1 := le_trans hk (two_pow_sub_one_ge k hk)
    have h1 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ s.card)
    linarith
  have hN_ne : N ≠ 0 := hN.ne'
  have hterm : ∀ v ∈ s, c v * (N - c v) ^ (k - 1) ≤
      N ^ k * ((1 / m) * a ^ (k - 1) + q a * (c v / N - 1 / m)) := by
    intro v hv
    have hcv0 : 0 ≤ c v := hc0 v hv
    have hcvN : c v ≤ N := by
      rw [← hsum]
      exact Finset.single_le_sum (fun u hu => hc0 u hu) hv
    have hx0 : 0 ≤ c v / N := div_nonneg hcv0 hN.le
    have hx1 : c v / N ≤ 1 := (div_le_one hN).mpr hcvN
    have hineq := tangent_ineq_unit k hk hx0 hx1
    have hscale : c v * (N - c v) ^ (k - 1) = N ^ k * ((c v / N) * (1 - c v / N) ^ (k - 1)) := by
      have hpow : N ^ k = N * N ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have h1 : N - c v = N * (1 - c v / N) := by field_simp
      rw [h1, mul_pow]
      calc c v * (N ^ (k - 1) * (1 - c v / N) ^ (k - 1))
          = (N * N ^ (k - 1)) * ((c v / N) * (1 - c v / N) ^ (k - 1)) := by
            field_simp
        _ = N ^ k * ((c v / N) * (1 - c v / N) ^ (k - 1)) := by rw [← hpow]
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hineq (pow_nonneg hN.le _)
  calc
    ∑ v ∈ s, c v * (N - c v) ^ (k - 1)
        ≤ ∑ v ∈ s, N ^ k * ((1 / m) * a ^ (k - 1) + q a * (c v / N - 1 / m)) :=
          Finset.sum_le_sum hterm
    _ = N ^ k * ∑ v ∈ s, ((1 / m) * a ^ (k - 1) + q a * (c v / N - 1 / m)) := by
          rw [← Finset.mul_sum]
    _ = N ^ k * ((∑ _v ∈ s, (1 / m) * a ^ (k - 1)) + q a * ∑ v ∈ s, (c v / N - 1 / m)) := by
          rw [Finset.sum_add_distrib]
          congr 2
          rw [← Finset.mul_sum]
    _ = N ^ k * a ^ (k - 1) := by
          have hs1 : ∑ _v ∈ s, (1 / m) * a ^ (k - 1) = a ^ (k - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, hm_real]
            field_simp [hm_pos.ne']
          have hs2 : ∑ v ∈ s, (c v / N - 1 / m) = 0 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, div_self hN_ne, Finset.sum_const,
              nsmul_eq_mul, hm_real]
            field_simp [hm_pos.ne']
            ring
          rw [hs1, hs2, mul_zero, add_zero]

private lemma pgBases_succ (k : ℕ) :
    OMA.S_mo_234811.pgBases (k + 1) =
      (((2 : ℝ) ^ (k + 1) - 1) * (2 : ℝ) ^ k / ((k : ℝ) + 1)) * OMA.S_mo_234811.pgBases k := by
  unfold OMA.S_mo_234811.pgBases
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  have hprod : ∏ i ∈ Finset.range k, ((2 : ℝ) ^ (k + 1) - 2 ^ (i + 1)) =
      (2 : ℝ) ^ k * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
    have hcongr : ∀ i ∈ Finset.range k, (2 : ℝ) ^ (k + 1) - 2 ^ (i + 1) =
        2 * ((2 : ℝ) ^ k - 2 ^ i) := fun i _ => by ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  rw [hprod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac0 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

private lemma card_fintype_eq_two_pow {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {k : ℕ} (hk : Module.finrank (ZMod 2) V = k) : Fintype.card V = 2 ^ k := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hk
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc v + v = (1 : ZMod 2) • v + (1 : ZMod 2) • v := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • v := (add_smul 1 1 v).symm
    _ = 0 := by rw [h11, zero_smul]

private lemma linearIndependent_injOn {I V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Finset I} {f : I → V} (hSind : LinearIndependent (ZMod 2) (fun s : S => f s.1)) :
    Set.InjOn f (S : Set I) := by
  intro j₁ hj₁ j₂ hj₂ heq
  by_contra hne
  let c : S → ZMod 2 := fun s => if s.1 = j₁ ∨ s.1 = j₂ then 1 else 0
  have hc0 : ∑ s : S, c s • f s.1 = 0 := by
    have hpair : c = fun s => (if s.1 = j₁ then 1 else 0) + (if s.1 = j₂ then 1 else 0) := by
      funext s
      by_cases h1 : s.1 = j₁
      · have h2 : s.1 ≠ j₂ := fun h => hne (h1.symm.trans h)
        dsimp only [c]
        rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : s.1 = j₂
        · dsimp only [c]
          rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
        · dsimp only [c]
          rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2, add_zero]
    rw [hpair]
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ s : S, (if s.1 = j₁ then (1 : ZMod 2) else 0) • f s.1 = f j₁ := by
      rw [Finset.sum_eq_single (⟨j₁, hj₁⟩ : S)]
      · simp
      · intro s _ hsn
        have : s.1 ≠ j₁ := fun h => hsn (Subtype.ext h)
        simp [this]
      · intro hb; exact absurd (Finset.mem_univ (⟨j₁, hj₁⟩ : S)) hb
    have hs2 : ∑ s : S, (if s.1 = j₂ then (1 : ZMod 2) else 0) • f s.1 = f j₂ := by
      rw [Finset.sum_eq_single (⟨j₂, hj₂⟩ : S)]
      · simp
      · intro s _ hsn
        have : s.1 ≠ j₂ := fun h => hsn (Subtype.ext h)
        simp [this]
      · intro hb; exact absurd (Finset.mem_univ (⟨j₂, hj₂⟩ : S)) hb
    rw [hs1, hs2, heq]
    exact zmod2_add_self (f j₂)
  have hall := Fintype.linearIndependent_iff.mp hSind c hc0 ⟨j₁, hj₁⟩
  simp [c] at hall

private lemma mem_span_range_fin_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {r : ℕ} (g : Fin r → V) (v : V) :
    v ∈ Submodule.span F (Set.range g) ↔ ∃ c : Fin r → F, ∑ i : Fin r, c i • g i = v := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro x ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      simp [add_smul, Finset.sum_add_distrib, h₁, h₂]
    · rintro a _ _ ⟨c, h⟩
      refine ⟨a • c, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, h]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma linearIndependent_fin_snoc_iff {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {r : ℕ} (g : Fin r → V) (v : V) :
    LinearIndependent F (Fin.snoc g v) ↔
      LinearIndependent F g ∧ v ∉ Submodule.span F (Set.range g) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hc : Fin.snoc g v ∘ Fin.castSucc = g := funext fun i => by simp
      rw [← hc]
      exact h.comp Fin.castSucc (Fin.castSucc_injective r)
    · intro hv
      rw [mem_span_range_fin_iff] at hv
      obtain ⟨c, hc⟩ := hv
      let d : Fin (r + 1) → F := Fin.snoc c (-1)
      have hzero : ∑ i : Fin (r + 1), d i • (Fin.snoc g v : Fin (r + 1) → V) i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hc, neg_one_smul, add_neg_cancel]
      have hall := Fintype.linearIndependent_iff.mp h d hzero (Fin.last r)
      simp [d] at hall
  · rintro ⟨hg, hv⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra hne
      have hmem : v ∈ Submodule.span F (Set.range g) := by
        rw [mem_span_range_fin_iff]
        refine ⟨fun j => -(c (Fin.last r))⁻¹ * c j.castSucc, ?_⟩
        have h1 : c (Fin.last r) • v = -(∑ j : Fin r, c j.castSucc • g j) :=
          eq_neg_of_add_eq_zero_right hc
        have h2 : v = (c (Fin.last r))⁻¹ • (-(∑ j : Fin r, c j.castSucc • g j)) := by
          rw [← h1, inv_smul_smul₀ hne]
        rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [neg_mul, neg_smul, mul_smul]
      exact hv hmem
    have hc' : ∑ j : Fin r, c j.castSucc • g j = 0 := by
      simpa [hlast] using hc
    have hinit := Fintype.linearIndependent_iff.mp hg (fun j => c j.castSucc) hc'
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j
      exact hinit j

private lemma card_ordIndep {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {k : ℕ} (hk : Module.finrank (ZMod 2) V = k) :
    ∀ r ≤ k, Fintype.card {f : Fin r → V // LinearIndependent (ZMod 2) f} =
      ∏ i ∈ Finset.range r, (2 ^ k - 2 ^ i) := by
  intro r
  induction r with
  | zero =>
      intro _
      rw [Finset.prod_range_zero]
      exact Fintype.card_eq_one_iff.mpr
        ⟨⟨Fin.elim0, linearIndependent_empty_type⟩, fun ⟨g, _⟩ =>
          Subtype.ext (funext fun i => Fin.elim0 i)⟩
  | succ r ih =>
      intro hrk
      have hrk' : r ≤ k := by omega
      have hVcard : Fintype.card V = 2 ^ k := card_fintype_eq_two_pow hk
      let E : {f : Fin (r + 1) → V // LinearIndependent (ZMod 2) f} ≃
          Σ g : {g : Fin r → V // LinearIndependent (ZMod 2) g},
            {v : V // v ∉ Submodule.span (ZMod 2) (Set.range g.1)} := {
        toFun := fun f =>
          ⟨⟨Fin.init f.1, by
              have h := (linearIndependent_fin_snoc_iff (Fin.init f.1) (f.1 (Fin.last r))).mp
                (by simpa only [Fin.snoc_init_self] using f.2)
              exact h.1⟩,
            ⟨f.1 (Fin.last r), by
              have h := (linearIndependent_fin_snoc_iff (Fin.init f.1) (f.1 (Fin.last r))).mp
                (by simpa only [Fin.snoc_init_self] using f.2)
              exact h.2⟩⟩
        invFun := fun ⟨g, v⟩ =>
          ⟨Fin.snoc g.1 v.1, (linearIndependent_fin_snoc_iff g.1 v.1).mpr ⟨g.2, v.2⟩⟩
        left_inv := fun f => by
          apply Subtype.ext
          exact Fin.snoc_init_self f.1
        right_inv := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ => by
          ext i
          · simp [Fin.init_snoc]
          · simp }
      have hfiber : ∀ g : {g : Fin r → V // LinearIndependent (ZMod 2) g},
          Fintype.card {v : V // v ∉ Submodule.span (ZMod 2) (Set.range g.1)} = 2 ^ k - 2 ^ r := by
        intro g
        let W := Submodule.span (ZMod 2) (Set.range g.1)
        have hWrank : Module.finrank (ZMod 2) W = r := by
          rw [finrank_span_eq_card g.2, Fintype.card_fin]
        have hWcard : Fintype.card W = 2 ^ r := card_fintype_eq_two_pow hWrank
        have hsplit := Fintype.card_subtype_compl (fun v : V => v ∈ W)
        have hWmem : Fintype.card {v : V // v ∈ W} = Fintype.card W := rfl
        rw [hsplit, hVcard, hWmem, hWcard]
      rw [Fintype.card_congr E, Fintype.card_sigma]
      simp_rw [hfiber]
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ih hrk', Finset.prod_range_succ]

private lemma card_unordIndep {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {k : ℕ} (hk : Module.finrank (ZMod 2) V = k) :
    ({B : Finset V | B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V))}.ncard : ℝ) =
      OMA.S_mo_234811.pgBases k := by
  let Ord := {f : Fin k → V // LinearIndependent (ZMod 2) f}
  let Unord := {B : Finset V // B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V))}
  let π : Ord → Unord := fun ⟨f, hf⟩ =>
    let B : Finset V := Finset.univ.image f
    let hBcard : B.card = k := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
    let eB : Fin k ≃ B := Equiv.ofBijective
      (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun i j hij => hf.injective (congrArg Subtype.val hij),
       fun ⟨v, hv⟩ => by
         obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
         exact ⟨i, rfl⟩⟩
    let hBind : LinearIndependent (ZMod 2) (fun v : B => (v : V)) := by
      have hcomp : (fun v : B => (v : V)) ∘ eB = f := funext fun _ => rfl
      have h1 : LinearIndependent (ZMod 2) ((fun v : B => (v : V)) ∘ eB) := by
        rw [hcomp]
        exact hf
      exact (linearIndependent_equiv eB).mp h1
    ⟨B, hBcard, hBind⟩
  have hfiber : ∀ B : Unord, Fintype.card {x : Ord // π x = B} = Nat.factorial k := by
    intro B
    let E : {x : Ord // π x = B} ≃ (Fin k ≃ B.1) := {
      toFun := fun ⟨⟨f, hf⟩, hπ⟩ =>
        have hBeq : Finset.univ.image f = B.1 := congrArg (fun u : Unord => u.1) hπ
        let toFun : Fin k → B.1 := fun i => ⟨f i, by
          rw [← hBeq]
          exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
        have hbij : Function.Bijective toFun := by
          constructor
          · intro i j hij
            exact hf.injective (congrArg Subtype.val hij)
          · rintro ⟨v, hv⟩
            rw [← hBeq, Finset.mem_image] at hv
            obtain ⟨i, _, rfl⟩ := hv
            exact ⟨i, rfl⟩
        Equiv.ofBijective toFun hbij
      invFun := fun e =>
        let f : Fin k → V := fun i => (e i : V)
        have hf : LinearIndependent (ZMod 2) f := B.2.2.comp e e.injective
        have hBeq : Finset.univ.image f = B.1 := by
          ext v
          simp only [f, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            exact (e i).2
          · intro hv
            exact ⟨e.symm ⟨v, hv⟩, by simp⟩
        ⟨⟨f, hf⟩, Subtype.ext hBeq⟩
      left_inv := fun ⟨⟨f, hf⟩, hπ⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        rfl
      right_inv := fun e => by
        ext i
        rfl }
    let e₀ : Fin k ≃ B.1 := Fintype.equivOfCardEq (by simp [B.2.1])
    let Eperm : (Fin k ≃ B.1) ≃ Equiv.Perm (Fin k) := {
      toFun := fun e => e.trans e₀.symm
      invFun := fun p => p.trans e₀
      left_inv := fun e => by ext i; simp
      right_inv := fun p => by ext i; simp }
    rw [Fintype.card_congr E, Fintype.card_congr Eperm, Fintype.card_perm, Fintype.card_fin]
  have hcard_eq : Fintype.card Ord = Fintype.card Unord * Nat.factorial k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv π), Fintype.card_sigma]
    simp_rw [hfiber]
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hord : Fintype.card Ord = ∏ i ∈ Finset.range k, (2 ^ k - 2 ^ i) :=
    card_ordIndep hk k le_rfl
  have hUnord_real : (Fintype.card Unord : ℝ) = OMA.S_mo_234811.pgBases k := by
    have hnat : Fintype.card Unord * Nat.factorial k = ∏ i ∈ Finset.range k, (2 ^ k - 2 ^ i) := by
      linarith
    have hreal : (Fintype.card Unord : ℝ) * (Nat.factorial k : ℝ) =
        ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
      have h1 := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at h1
      have hprod : (∏ i ∈ Finset.range k, ((2 ^ k - 2 ^ i : ℕ) : ℝ)) =
          ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik : i ≤ k := (Finset.mem_range.mp hi).le
        have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hik
        rw [Nat.cast_sub hle]
        push_cast
        rfl
      linarith [h1, hprod]
    unfold OMA.S_mo_234811.pgBases
    have hfac0 : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    exact (eq_div_iff hfac0).mpr hreal
  have hncard : {B : Finset V | B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V))}.ncard =
      Fintype.card Unord := by
    let s : Finset (Finset V) :=
      Finset.univ.filter (fun B : Finset V => B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V)))
    have hs : (s : Set (Finset V)) =
        {B : Finset V | B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V))} := by
      ext B
      simp [s]
    rw [← hs, Set.ncard_coe_finset, ← Fintype.card_coe s]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun B => by simp [s])
  rw [hncard, hUnord_real]

private noncomputable def infoSetsGen {I V : Type} [Fintype I] [AddCommGroup V]
    [Module (ZMod 2) V] (k : ℕ) (f : I → V) : ℕ :=
  (Finset.univ.filter (fun S : Finset I =>
    S.card = k ∧ LinearIndependent (ZMod 2) (fun j : S => f j))).card

private lemma infoSetsGen_le (k : ℕ) (hk : 1 ≤ k) :
    ∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module (ZMod 2) V] [Finite V],
      Module.finrank (ZMod 2) V = k →
      ∀ f : I → V,
        (infoSetsGen k f : ℝ) ≤
          OMA.S_mo_234811.pgBases k * ((Fintype.card I : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
      intro I V _ _ _ _ _ f
      have hpg1 : OMA.S_mo_234811.pgBases 1 = 1 := by
        unfold OMA.S_mo_234811.pgBases
        norm_num
      have hden1 : (2 : ℝ) ^ (1 : ℕ) - 1 = 1 := by norm_num
      rw [hpg1, hden1, div_one, one_mul, pow_one]
      let ℱ := Finset.univ.filter (fun S : Finset I =>
        S.card = 1 ∧ LinearIndependent (ZMod 2) (fun j : S => f j))
      have hsub : ℱ ⊆ Finset.univ.image (fun i : I => ({i} : Finset I)) := by
        intro S hS
        rw [Finset.mem_filter] at hS
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS.2.1
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hle : ℱ.card ≤ Fintype.card I := by
        calc ℱ.card ≤ (Finset.univ.image (fun i : I => ({i} : Finset I))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset I).card := Finset.card_image_le
          _ = Fintype.card I := Finset.card_univ
      exact_mod_cast hle
  | succ k' hk' ih =>
      intro I V _ _ _ _ hrank f
      let k := k' + 1
      have hk2 : 2 ≤ k := by omega
      let : Fintype V := Fintype.ofFinite V
      have hVcard : Fintype.card V = 2 ^ k := card_fintype_eq_two_pow hrank
      let ℱ := Finset.univ.filter (fun S : Finset I =>
        S.card = k ∧ LinearIndependent (ZMod 2) (fun j : S => f j))
      let I_nz : Finset I := Finset.univ.filter (fun i : I => f i ≠ 0)
      let n₀ := I_nz.card
      have hn₀_le : n₀ ≤ Fintype.card I := by
        calc n₀ ≤ (Finset.univ : Finset I).card := Finset.card_filter_le _ _
          _ = Fintype.card I := Finset.card_univ
      let V_nz : Finset V := Finset.univ.erase 0
      have hV_nz_card : V_nz.card = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : V)), Finset.card_univ, hVcard]
      have hsum_pair : k * ℱ.card = ∑ j ∈ I_nz, (ℱ.filter (fun S => j ∈ S)).card := by
        have hL : k * ℱ.card = ∑ S ∈ ℱ, S.card := by
          have hc : ∀ S ∈ ℱ, S.card = k := fun S hS => (Finset.mem_filter.mp hS).2.1
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
        have hM : ∑ S ∈ ℱ, S.card = ∑ S ∈ ℱ, ∑ j : I, if j ∈ S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hR : ∑ S ∈ ℱ, ∑ j : I, (if j ∈ S then 1 else 0) =
            ∑ j : I, (ℱ.filter (fun S => j ∈ S)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (Finset.card_filter (fun S => j ∈ S) ℱ).symm
        have hzero : ∑ j ∈ Finset.univ.filter (fun i : I => ¬ (f i ≠ 0)),
            (ℱ.filter (fun S => j ∈ S)).card = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          have hfj : f j = 0 := not_not.mp hj.2
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro S hS hjS
          have hS' := (Finset.mem_filter.mp hS).2.2
          exact hS'.ne_zero ⟨j, hjS⟩ hfj
        rw [hL, hM, hR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => f i ≠ 0)]
        change (∑ j ∈ I_nz, (ℱ.filter (fun S => j ∈ S)).card) +
            ∑ j ∈ Finset.univ.filter (fun i : I => ¬ (f i ≠ 0)), (ℱ.filter (fun S => j ∈ S)).card =
          ∑ j ∈ I_nz, (ℱ.filter (fun S => j ∈ S)).card
        rw [hzero, add_zero]
      have hfiber_step : ∀ v ∈ V_nz, ∀ j ∈ I_nz.filter (fun i => f i = v),
          (ℱ.filter (fun S => j ∈ S)).card =
            infoSetsGen k' (fun i : {i : I // f i ≠ 0 ∧ f i ≠ v} =>
              Submodule.mkQ (Submodule.span (ZMod 2) {v}) (f i.1)) := by
        intro v hv j hj
        have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
        have hfj : f j = v := (Finset.mem_filter.mp hj).2
        let L := Submodule.span (ZMod 2) ({v} : Set V)
        let π := Submodule.mkQ L
        let T := {i : I // f i ≠ 0 ∧ f i ≠ v}
        let ℱ_v := Finset.univ.filter (fun S' : Finset T =>
          S'.card = k' ∧ LinearIndependent (ZMod 2) (fun i : S' => π (f i.1)))
        let E : {S : Finset I // S ∈ ℱ.filter (fun S => j ∈ S)} ≃ {S' : Finset T // S' ∈ ℱ_v} := {
          toFun := fun ⟨S, hS⟩ =>
            have hmem : S ∈ ℱ ∧ j ∈ S := Finset.mem_filter.mp hS
            have hScard : S.card = k := (Finset.mem_filter.mp hmem.1).2.1
            have hSind : LinearIndependent (ZMod 2) (fun s : S => f s.1) :=
              (Finset.mem_filter.mp hmem.1).2.2
            have hsub_T : ∀ i ∈ S.erase j, f i ≠ 0 ∧ f i ≠ v := by
              intro i hi
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
              refine ⟨hSind.ne_zero ⟨i, hiS⟩, ?_⟩
              intro hfi
              exact hij (linearIndependent_injOn hSind hiS hmem.2 (hfi.trans hfj.symm))
            let S' : Finset T := Finset.univ.filter (fun x : T => x.1 ∈ S.erase j)
            have hS'card : S'.card = k' := by
              let f_emb : T → I := Subtype.val
              have himg : S'.image f_emb = S.erase j := by
                ext i
                simp only [S', f_emb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                constructor
                · rintro ⟨x, hx, rfl⟩
                  exact hx
                · intro hi
                  exact ⟨⟨i, hsub_T i hi⟩, hi, rfl⟩
              rw [← Finset.card_image_of_injective S' Subtype.val_injective]
              change (S'.image f_emb).card = k'
              rw [himg, Finset.card_erase_of_mem hmem.2, hScard]
              omega
            have hS'ind : LinearIndependent (ZMod 2) (fun i : S' => π (f i.1.1)) := by
              rw [Fintype.linearIndependent_iff]
              intro a ha x
              have hker : (∑ t : S', a t • f t.1.1) ∈ L := by
                have hπsum : π (∑ t : S', a t • f t.1.1) = 0 := by
                  rw [map_sum]
                  simp_rw [map_smul]
                  exact ha
                rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hπsum
              rw [Submodule.mem_span_singleton] at hker
              obtain ⟨b, hb⟩ := hker
              let c : S → ZMod 2 := fun s =>
                if hsj : s.1 = j then b
                else if hs : ∃ (hp : f s.1 ≠ 0 ∧ f s.1 ≠ v), (⟨s.1, hp⟩ : T) ∈ S' then
                  a ⟨⟨s.1, hs.1⟩, hs.2⟩
                else 0
              have hc0 : ∑ s : S, c s • f s.1 = 0 := by
                have hsplit := Finset.add_sum_erase (Finset.univ : Finset S)
                  (fun s : S => c s • f s.1) (Finset.mem_univ ⟨j, hmem.2⟩)
                have hjterm : c ⟨j, hmem.2⟩ • f j = b • v := by
                  simp [c, hfj]
                have hrest : ∑ s ∈ (Finset.univ : Finset S).erase ⟨j, hmem.2⟩, c s • f s.1 =
                    ∑ t : S', a t • f t.1.1 := by
                  refine Finset.sum_bij (fun s hs =>
                    have hsne : s ≠ ⟨j, hmem.2⟩ := (Finset.mem_erase.mp hs).1
                    have hsj : s.1 ≠ j := fun h => hsne (Subtype.ext h)
                    have hser : s.1 ∈ S.erase j := Finset.mem_erase.mpr ⟨hsj, s.2⟩
                    ⟨⟨s.1, hsub_T s.1 hser⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hser⟩⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun s₁ _ s₂ _ h => Subtype.ext (congrArg (fun t : S' => t.1.1) h))
                    (fun t _ => by
                      have htser : t.1.1 ∈ S.erase j := (Finset.mem_filter.mp t.2).2
                      have htS : t.1.1 ∈ S := (Finset.mem_erase.mp htser).2
                      have htne : t.1.1 ≠ j := (Finset.mem_erase.mp htser).1
                      refine ⟨⟨t.1.1, htS⟩, Finset.mem_erase.mpr ⟨fun h => htne (congrArg Subtype.val h),
                        Finset.mem_univ _⟩, ?_⟩
                      exact Subtype.ext (Subtype.ext rfl))
                    (fun s hs => by
                      have hsne : s ≠ ⟨j, hmem.2⟩ := (Finset.mem_erase.mp hs).1
                      have hsj : s.1 ≠ j := fun h => hsne (Subtype.ext h)
                      have hser : s.1 ∈ S.erase j := Finset.mem_erase.mpr ⟨hsj, s.2⟩
                      have hmemS' : (⟨s.1, hsub_T s.1 hser⟩ : T) ∈ S' :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hser⟩
                      have hex : ∃ (hp : f s.1 ≠ 0 ∧ f s.1 ≠ v), (⟨s.1, hp⟩ : T) ∈ S' :=
                        ⟨hsub_T s.1 hser, hmemS'⟩
                      simp only [c, dif_neg hsj, dif_pos hex])
                rw [← hsplit, hjterm, hrest, hb]
                exact zmod2_add_self _
              have hall := Fintype.linearIndependent_iff.mp hSind c hc0
              have hxser : x.1.1 ∈ S.erase j := (Finset.mem_filter.mp x.2).2
              have hxS : x.1.1 ∈ S := (Finset.mem_erase.mp hxser).2
              have hxne : x.1.1 ≠ j := (Finset.mem_erase.mp hxser).1
              have hcx := hall ⟨x.1.1, hxS⟩
              have hex : ∃ (hp : f x.1.1 ≠ 0 ∧ f x.1.1 ≠ v), (⟨x.1.1, hp⟩ : T) ∈ S' :=
                ⟨x.1.2, x.2⟩
              dsimp only [c] at hcx
              rw [dif_neg hxne, dif_pos hex] at hcx
              exact hcx
            ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'card, hS'ind⟩⟩
          invFun := fun ⟨S', hS'⟩ =>
            have hS'mem := (Finset.mem_filter.mp hS').2
            let S : Finset I := insert j (S'.image Subtype.val)
            have hjnot : j ∉ S'.image Subtype.val := by
              intro hjmem
              obtain ⟨t, _, htj⟩ := Finset.mem_image.mp hjmem
              exact t.2.2 (htj ▸ hfj)
            have hScard : S.card = k := by
              rw [Finset.card_insert_of_notMem hjnot, Finset.card_image_of_injective _ Subtype.val_injective,
                hS'mem.1]
            have hSind : LinearIndependent (ZMod 2) (fun s : S => f s.1) := by
              rw [Fintype.linearIndependent_iff]
              intro c hc s
              have hπsum : ∑ s : S, c s • π (f s.1) = 0 := by
                have h1 := congrArg π hc
                rw [map_zero, map_sum] at h1
                simpa [map_smul] using h1
              have hjS : j ∈ S := Finset.mem_insert_self j _
              have hsplit_π := Finset.add_sum_erase (Finset.univ : Finset S)
                (fun s : S => c s • π (f s.1)) (Finset.mem_univ ⟨j, hjS⟩)
              have hπj : π (f j) = 0 := by
                rw [hfj]
                exact (Submodule.mkQ_apply L v).symm ▸ (Submodule.Quotient.mk_eq_zero L).mpr
                  (Submodule.subset_span (Set.mem_singleton v))
              have hrest_π : ∑ s ∈ (Finset.univ : Finset S).erase ⟨j, hjS⟩, c s • π (f s.1) =
                  ∑ t : S', c ⟨t.1.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ t.2)⟩ •
                    π (f t.1.1) := by
                symm
                refine Finset.sum_bij (fun t _ =>
                    (⟨t.1.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ t.2)⟩ : S))
                  (fun t _ => Finset.mem_erase.mpr
                    ⟨fun h => t.1.2.2 ((congrArg (fun x : S => f x.1) h).trans hfj), Finset.mem_univ _⟩)
                  (fun t₁ _ t₂ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : S => x.1) h)))
                  (fun s hs => by
                    have hsne : s ≠ ⟨j, hjS⟩ := (Finset.mem_erase.mp hs).1
                    have hsj : s.1 ≠ j := fun h => hsne (Subtype.ext h)
                    have hsim : s.1 ∈ S'.image Subtype.val :=
                      (Finset.mem_insert.mp s.2).resolve_left hsj
                    obtain ⟨t, htS', hts⟩ := Finset.mem_image.mp hsim
                    exact ⟨⟨t, htS'⟩, Finset.mem_univ _, Subtype.ext hts⟩)
                  (fun t _ => rfl)
              rw [← hsplit_π, hπj, smul_zero, zero_add, hrest_π] at hπsum
              have hzero_rest := Fintype.linearIndependent_iff.mp hS'mem.2 _ hπsum
              have hsplit := Finset.add_sum_erase (Finset.univ : Finset S)
                (fun s : S => c s • f s.1) (Finset.mem_univ ⟨j, hjS⟩)
              have hrest0 : ∑ s ∈ (Finset.univ : Finset S).erase ⟨j, hjS⟩, c s • f s.1 = 0 := by
                refine Finset.sum_eq_zero fun s hs => ?_
                have hsne : s ≠ ⟨j, hjS⟩ := (Finset.mem_erase.mp hs).1
                have hsj : s.1 ≠ j := fun h => hsne (Subtype.ext h)
                have hsim : s.1 ∈ S'.image Subtype.val :=
                  (Finset.mem_insert.mp s.2).resolve_left hsj
                obtain ⟨t, htS', hts⟩ := Finset.mem_image.mp hsim
                have hct := hzero_rest ⟨t, htS'⟩
                have hs_eq : s = ⟨t.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htS')⟩ :=
                  Subtype.ext hts.symm
                rw [hs_eq, hct, zero_smul]
              rw [← hsplit, hrest0, add_zero, hfj] at hc
              have hc_j : c ⟨j, hjS⟩ = 0 := (smul_eq_zero.mp hc).resolve_right hv0
              by_cases hsj : s = ⟨j, hjS⟩
              · exact hsj ▸ hc_j
              · have hsj' : s.1 ≠ j := fun h => hsj (Subtype.ext h)
                have hsim : s.1 ∈ S'.image Subtype.val :=
                  (Finset.mem_insert.mp s.2).resolve_left hsj'
                obtain ⟨t, htS', hts⟩ := Finset.mem_image.mp hsim
                have hs_eq : s = ⟨t.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ htS')⟩ :=
                  Subtype.ext hts.symm
                rw [hs_eq]
                exact hzero_rest ⟨t, htS'⟩
            ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard, hSind⟩,
              Finset.mem_insert_self j _⟩⟩
          left_inv := fun ⟨S, hS⟩ => by
            apply Subtype.ext
            have hmem := (Finset.mem_filter.mp hS).2
            ext i
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (rfl | ⟨t, ht, rfl⟩)
              · exact hmem
              · exact (Finset.mem_erase.mp ht).2
            · intro hi
              by_cases hij : i = j
              · exact Or.inl hij
              · have hS' := (Finset.mem_filter.mp hS).1
                have hSind' : LinearIndependent (ZMod 2) (fun s : S => f s.1) :=
                  (Finset.mem_filter.mp hS').2.2
                have hne0 : f i ≠ 0 := hSind'.ne_zero ⟨i, hi⟩
                have hnev : f i ≠ v := fun hfi =>
                  hij (linearIndependent_injOn hSind' hi hmem (hfi.trans hfj.symm))
                exact Or.inr ⟨⟨i, hne0, hnev⟩, Finset.mem_erase.mpr ⟨hij, hi⟩, rfl⟩
          right_inv := fun ⟨S', hS'⟩ => by
            apply Subtype.ext
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨hxj, (hx | ⟨y, hy, hyx⟩)⟩
              · exact absurd hx hxj
              · rwa [← Subtype.ext hyx]
            · intro hx
              exact ⟨fun h => x.2.2 (h ▸ hfj), Or.inr ⟨x, hx, rfl⟩⟩ }
        have hcardE := Fintype.card_congr E
        simpa only [Fintype.card_coe, infoSetsGen, ℱ_v, T, L, π] using hcardE
      have hsum_grouped : ∑ j ∈ I_nz, (ℱ.filter (fun S => j ∈ S)).card =
          ∑ v ∈ V_nz, (I_nz.filter (fun i => f i = v)).card *
            infoSetsGen k' (fun i : {i : I // f i ≠ 0 ∧ f i ≠ v} =>
              Submodule.mkQ (Submodule.span (ZMod 2) {v}) (f i.1)) := by
        have hmap : ∀ j ∈ I_nz, f j ∈ V_nz := fun j hj =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hcon : ∀ j ∈ I_nz.filter (fun i => f i = v),
            (ℱ.filter (fun S => j ∈ S)).card =
              infoSetsGen k' (fun i : {i : I // f i ≠ 0 ∧ f i ≠ v} =>
                Submodule.mkQ (Submodule.span (ZMod 2) {v}) (f i.1)) := hfiber_step v hv
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
      by_cases hn₀0 : n₀ = 0
      · have hℱ0 : ℱ.card = 0 := by
          have h0 : ∑ j ∈ I_nz, (ℱ.filter (fun S => j ∈ S)).card = 0 := by
            have hI : I_nz = ∅ := Finset.card_eq_zero.mp hn₀0
            simp [hI]
          rw [h0] at hsum_pair
          have hmul0 : (k' + 1) * ℱ.card = 0 := hsum_pair
          exact (mul_eq_zero.mp hmul0).resolve_left (Nat.succ_ne_zero k')
        change (ℱ.card : ℝ) ≤ _
        rw [hℱ0, Nat.cast_zero]
        have hpg0 : 0 ≤ OMA.S_mo_234811.pgBases k := by
          unfold OMA.S_mo_234811.pgBases
          refine div_nonneg (Finset.prod_nonneg fun i hi => ?_) (by positivity)
          have hik : i ≤ k := (Finset.mem_range.mp hi).le
          have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hik
          linarith
        have hden0 : 0 ≤ ((Fintype.card I : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
          refine pow_nonneg (div_nonneg (Nat.cast_nonneg _) ?_) _
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.one_le_two_pow (n := k))
          linarith
        exact mul_nonneg hpg0 hden0
      · have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn₀0
        let c : V → ℕ := fun v => (I_nz.filter (fun i => f i = v)).card
        have hsum_c : ∑ v ∈ V_nz, c v = n₀ := by
          have hmap : ∀ j ∈ I_nz, f j ∈ V_nz := fun j hj =>
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩
          have h1 := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
          simpa [c, n₀] using h1
        have hbound_v : ∀ v ∈ V_nz,
            ((c v * infoSetsGen k' (fun i : {i : I // f i ≠ 0 ∧ f i ≠ v} =>
              Submodule.mkQ (Submodule.span (ZMod 2) {v}) (f i.1)) : ℕ) : ℝ) ≤
              (OMA.S_mo_234811.pgBases k' / ((2 : ℝ) ^ k' - 1) ^ k') *
                ((c v : ℝ) * ((n₀ : ℝ) - (c v : ℝ)) ^ k') := by
          intro v hv
          have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
          let L := Submodule.span (ZMod 2) ({v} : Set V)
          let Q := V ⧸ L
          have hLrank : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv0
          have hQrank : Module.finrank (ZMod 2) Q = k' := by
            have hq := Submodule.finrank_quotient_add_finrank L
            dsimp [Q]
            omega
          let T := {i : I // f i ≠ 0 ∧ f i ≠ v}
          have hTcard : Fintype.card T = n₀ - c v := by
            let E_T : T ≃ {i : I // i ∈ I_nz.filter (fun i => f i ≠ v)} := {
              toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hi.1⟩, hi.2⟩⟩
              invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,
                (Finset.mem_filter.mp hi).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
            rw [Fintype.card_congr E_T, Fintype.card_coe]
            have hadd : (I_nz.filter (fun i => f i = v)).card +
                (I_nz.filter (fun i => f i ≠ v)).card = I_nz.card := by
              rw [Finset.card_filter, Finset.card_filter]
              have hsum1 : ∑ i ∈ I_nz, ((if f i = v then 1 else 0) +
                  (if f i ≠ v then 1 else 0)) = ∑ _i ∈ I_nz, 1 := by
                refine Finset.sum_congr rfl fun i _ => by by_cases h : f i = v <;> simp [h]
              rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones] at hsum1
              exact hsum1
            dsimp [c, n₀]
            rw [← hadd, Nat.add_sub_cancel_left]
          have hih := ih T Q hQrank (fun i : T => Submodule.mkQ L (f i.1))
          have hcv_le : c v ≤ n₀ := Finset.card_filter_le _ _
          have hT_real : (Fintype.card T : ℝ) = (n₀ : ℝ) - (c v : ℝ) := by
            rw [hTcard, Nat.cast_sub hcv_le]
          rw [hT_real, div_pow] at hih
          push_cast
          have hcv0 : (0 : ℝ) ≤ (c v : ℝ) := Nat.cast_nonneg _
          calc (c v : ℝ) * (infoSetsGen k' _ : ℝ)
              ≤ (c v : ℝ) * (OMA.S_mo_234811.pgBases k' *
                  (((n₀ : ℝ) - (c v : ℝ)) ^ k' / ((2 : ℝ) ^ k' - 1) ^ k')) :=
                mul_le_mul_of_nonneg_left hih hcv0
            _ = (OMA.S_mo_234811.pgBases k' / ((2 : ℝ) ^ k' - 1) ^ k') *
                  ((c v : ℝ) * ((n₀ : ℝ) - (c v : ℝ)) ^ k') := by ring
        have hsum_real : (k : ℝ) * (ℱ.card : ℝ) ≤
            (OMA.S_mo_234811.pgBases k' / ((2 : ℝ) ^ k' - 1) ^ k') *
              ∑ v ∈ V_nz, (c v : ℝ) * ((n₀ : ℝ) - (c v : ℝ)) ^ k' := by
          have hk_eq : (k : ℝ) * (ℱ.card : ℝ) =
              ∑ v ∈ V_nz, ((c v * infoSetsGen k' (fun i : {i : I // f i ≠ 0 ∧ f i ≠ v} =>
                Submodule.mkQ (Submodule.span (ZMod 2) {v}) (f i.1)) : ℕ) : ℝ) := by
            have hnat : k * ℱ.card = ∑ v ∈ V_nz, c v * infoSetsGen k'
                (fun i : {i : I // f i ≠ 0 ∧ f i ≠ v} =>
                  Submodule.mkQ (Submodule.span (ZMod 2) {v}) (f i.1)) := by
              rw [hsum_pair, hsum_grouped]
            have hcast := congrArg (Nat.cast (R := ℝ)) hnat
            simpa only [Nat.cast_mul, Nat.cast_sum] using hcast
          rw [hk_eq, Finset.mul_sum]
          exact Finset.sum_le_sum hbound_v
        have hsum_c_real : ∑ v ∈ V_nz, (c v : ℝ) = (n₀ : ℝ) := by
          exact_mod_cast hsum_c
        have hineq := sum_mul_sub_pow_le k hk2 V_nz hV_nz_card (fun v => (c v : ℝ))
          (fun _ _ => Nat.cast_nonneg _) hn₀_pos hsum_c_real
        have hpgk'0 : 0 ≤ OMA.S_mo_234811.pgBases k' := by
          unfold OMA.S_mo_234811.pgBases
          refine div_nonneg (Finset.prod_nonneg fun i hi => ?_) (by positivity)
          have hik : i ≤ k' := (Finset.mem_range.mp hi).le
          have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k' := pow_le_pow_right₀ (by norm_num) hik
          linarith
        have hdenk'pos : 0 < ((2 : ℝ) ^ k' - 1) ^ k' := by
          refine pow_pos ?_ _
          have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ k' := pow_le_pow_right₀ (by norm_num) hk'
          linarith
        have hcomb := le_trans hsum_real
          (mul_le_mul_of_nonneg_left hineq (div_nonneg hpgk'0 hdenk'pos.le))
        have hpg_succ := pgBases_succ k'
        have h1m : 1 - 1 / ((2 : ℝ) ^ k - 1) =
            2 * ((2 : ℝ) ^ k' - 1) / ((2 : ℝ) ^ k - 1) := by
          have hkpos : (2 : ℝ) ^ k - 1 ≠ 0 := by
            have hmk : 2 ≤ 2 ^ k - 1 := le_trans hk2 (two_pow_sub_one_ge k hk2)
            have h1 : (2 : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hmk
            have h2 : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
              rw [Nat.cast_sub Nat.one_le_two_pow]; simp
            linarith
          have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ k' := by
            dsimp [k]; rw [pow_succ']
          field_simp [hkpos]
          rw [hpow]
          ring
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hRHS_eq : ((OMA.S_mo_234811.pgBases k' / ((2 : ℝ) ^ k' - 1) ^ k') *
            ((n₀ : ℝ) ^ k * (1 - 1 / ((2 : ℝ) ^ k - 1)) ^ (k - 1))) / (k : ℝ) =
            OMA.S_mo_234811.pgBases k * ((n₀ : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
          have hkm1 : k - 1 = k' := rfl
          rw [hkm1, h1m, div_pow, mul_pow]
          have hdenk : ((2 : ℝ) ^ k - 1) ^ k = ((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k - 1) ^ k' := by
            dsimp [k]; rw [pow_succ']
          have hpg_k : OMA.S_mo_234811.pgBases k =
              (((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ k' / (k : ℝ)) * OMA.S_mo_234811.pgBases k' := by
            simpa [k, Nat.cast_add, Nat.cast_one] using hpg_succ
          rw [hpg_k, div_pow, hdenk]
          have hdenk'ne : ((2 : ℝ) ^ k' - 1) ^ k' ≠ 0 := hdenk'pos.ne'
          have hdenk_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by
            have hmk : 2 ≤ 2 ^ k - 1 := le_trans hk2 (two_pow_sub_one_ge k hk2)
            have h1 : (2 : ℝ) ≤ ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast hmk
            have h2 : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
              rw [Nat.cast_sub Nat.one_le_two_pow]; simp
            linarith
          field_simp [hk_pos.ne', hdenk'ne, hdenk_ne]
        have hℱ_le_n0 : (ℱ.card : ℝ) ≤
            OMA.S_mo_234811.pgBases k * ((n₀ : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
          rw [← hRHS_eq, le_div_iff₀ hk_pos]
          linarith
        have hmono : ((n₀ : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k ≤
            ((Fintype.card I : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
          refine pow_le_pow_left₀ (div_nonneg hn₀_pos.le ?_) ?_ k
          · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.one_le_two_pow (n := k))
            linarith
          · refine div_le_div_of_nonneg_right (by exact_mod_cast hn₀_le) ?_
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.one_le_two_pow (n := k))
            linarith
        have hpg_nonneg : 0 ≤ OMA.S_mo_234811.pgBases k := by
          unfold OMA.S_mo_234811.pgBases
          refine div_nonneg (Finset.prod_nonneg fun i hi => ?_) (by positivity)
          have hik : i ≤ k := (Finset.mem_range.mp hi).le
          have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hik
          linarith
        exact le_trans hℱ_le_n0 (mul_le_mul_of_nonneg_left hmono hpg_nonneg)

end OMA.P_mo_234811

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_234811.main := by
  intro n k hk hkn
  constructor
  · intro G _
    have hfin : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k :=
      Module.finrank_fin_fun (ZMod 2)
    have hle := OMA.P_mo_234811.infoSetsGen_le k hk (Fin n) (Fin k → ZMod 2) hfin G.transpose
    have hinfo : OMA.S_mo_234811.infoSets G =
        OMA.P_mo_234811.infoSetsGen k G.transpose := by
      unfold OMA.S_mo_234811.infoSets OMA.P_mo_234811.infoSetsGen
      let s : Finset (Finset (Fin n)) := Finset.univ.filter (fun S : Finset (Fin n) =>
        S.card = k ∧ LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n)))
      have hs : (s : Set (Finset (Fin n))) = {S : Finset (Fin n) | S.card = k ∧
          LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n))} := by
        ext S
        simp [s]
      rw [← hs, Set.ncard_coe_finset]
    rw [hinfo]
    simpa only [Fintype.card_fin] using hle
  · rintro ⟨q, hnq⟩
    let m : ℕ := 2 ^ k - 1
    have hm_pos : 0 < m := by
      have h2k : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have hq_pos : 0 < q := by
      rcases q with _ | q'
      · simp at hnq; omega
      · exact Nat.succ_pos q'
    let V := Fin k → ZMod 2
    let V_nz : Finset V := Finset.univ.erase 0
    have hVcard : Fintype.card V = 2 ^ k := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hV_nz_card : V_nz.card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : V)), Finset.card_univ, hVcard]
    let e : Fin m ≃ V_nz := Fintype.equivOfCardEq (by simp [hV_nz_card])
    let colMap : Fin n → V := fun j => (e ⟨j.val % m, Nat.mod_lt _ hm_pos⟩).1
    let G : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of (fun r j => colMap j r)
    have hGT : G.transpose = colMap := by
      ext j r
      rfl
    have hfiber_card : ∀ v : V_nz, Fintype.card {j : Fin n // G.transpose j = v.1} = q := by
      intro v
      let E_fib : {j : Fin n // G.transpose j = v.1} ≃ Fin q := {
        toFun := fun ⟨j, _⟩ => ⟨j.val / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr (by
          calc j.val < n := j.2
            _ = m * q := hnq
            _ = q * m := mul_comm m q)⟩
        invFun := fun t =>
          let val := t.1 * m + (e.symm v).1
          have hlt : val < n := by
            have h1 : t.1 + 1 ≤ q := t.2
            have h2 : (e.symm v).1 < m := (e.symm v).2
            have hnq' : n = m * q := hnq
            calc val < t.1 * m + m := by omega
              _ = (t.1 + 1) * m := by ring
              _ ≤ q * m := Nat.mul_le_mul_right m h1
              _ = n := by rw [mul_comm, ← hnq']
          ⟨⟨val, hlt⟩, by
            rw [hGT]
            dsimp [colMap]
            have hmod : val % m = (e.symm v).1 := by
              dsimp [val]
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e.symm v).2]
            have hfin : (⟨val % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = e.symm v := Fin.ext hmod
            rw [hfin, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨j, hj⟩ => by
          apply Subtype.ext
          apply Fin.ext
          rw [hGT] at hj
          have hmod_eq : e ⟨j.val % m, Nat.mod_lt _ hm_pos⟩ = v := Subtype.ext hj
          have hmod : j.val % m = (e.symm v).1 := by
            have := congrArg e.symm hmod_eq
            rw [Equiv.symm_apply_apply] at this
            exact congrArg Fin.val this
          dsimp
          rw [← hmod, mul_comm, Nat.div_add_mod]
        right_inv := fun t => by
          apply Fin.ext
          dsimp
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
            Nat.div_eq_of_lt (e.symm v).2, zero_add] }
      rw [Fintype.card_congr E_fib, Fintype.card_fin]
    have hrank : G.rank = k := by
      have hsurj : LinearMap.range G.mulVecLin = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro w
        have hbasis : w = ∑ r : Fin k, w r • Pi.single r (1 : ZMod 2) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hbasis]
        refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
        have hr0 : (Pi.single r (1 : ZMod 2) : V) ≠ 0 := by
          intro h
          have := congrFun h r
          simp at this
        have hrmem : (Pi.single r (1 : ZMod 2) : V) ∈ V_nz :=
          Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ _⟩
        have hpos : 0 < Fintype.card {j : Fin n // G.transpose j = (⟨_, hrmem⟩ : V_nz).1} := by
          rw [hfiber_card]
          exact hq_pos
        obtain ⟨⟨j, hj⟩⟩ := Fintype.card_pos_iff.mp hpos
        refine ⟨Pi.single j (1 : ZMod 2), ?_⟩
        ext i
        change (G.mulVec (Pi.single j (1 : ZMod 2))) i = (Pi.single r (1 : ZMod 2) : V) i
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
        exact congrFun hj i
      change Module.finrank (ZMod 2) (LinearMap.range G.mulVecLin) = k
      rw [hsurj, finrank_top, Module.finrank_fin_fun]
    let Unord := {B : Finset V // B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V))}
    let ℱ := {S : Finset (Fin n) // S.card = k ∧
      LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n))}
    let π : ℱ → Unord := fun S =>
      let hinj := OMA.P_mo_234811.linearIndependent_injOn S.2.2
      let B : Finset V := S.1.image G.transpose
      have hBcard : B.card = k := by rw [Finset.card_image_of_injOn hinj, S.2.1]
      let eSB : S.1 ≃ B := {
        toFun := fun s => ⟨G.transpose s.1, Finset.mem_image_of_mem _ s.2⟩
        invFun := fun b =>
          let h := Finset.mem_image.mp b.2
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        left_inv := fun s => by
          apply Subtype.ext
          have hs := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem G.transpose s.2))
          exact hinj hs.1 s.2 hs.2
        right_inv := fun b => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp b.2)).2 }
      have hBind : LinearIndependent (ZMod 2) (fun v : B => (v : V)) := by
        have hcomp : (fun v : B => (v : V)) ∘ eSB = (fun s : S.1 => G.transpose s.1) :=
          funext fun _ => rfl
        have h1 : LinearIndependent (ZMod 2) ((fun v : B => (v : V)) ∘ eSB) := by
          rw [hcomp]
          exact S.2.2
        exact (linearIndependent_equiv eSB).mp h1
      ⟨B, hBcard, hBind⟩
    have hfib : ∀ B : Unord, Fintype.card {S : ℱ // π S = B} = q ^ k := by
      intro B
      let E_fib : {S : ℱ // π S = B} ≃ ((b : B.1) → {j : Fin n // G.transpose j = b.1}) := {
        toFun := fun ⟨S, hπ⟩ b =>
          have hmem : b.1 ∈ S.1.image G.transpose := by
            have hBeq : S.1.image G.transpose = B.1 := congrArg (fun u : Unord => u.1) hπ
            rw [hBeq]
            exact b.2
          let h := Finset.mem_image.mp hmem
          ⟨Classical.choose h, (Classical.choose_spec h).2⟩
        invFun := fun g =>
          let S : Finset (Fin n) := Finset.univ.image (fun b : B.1 => (g b).1)
          have hginj : Function.Injective (fun b : B.1 => (g b).1) := by
            intro b₁ b₂ h
            have := congrArg G.transpose h
            rw [(g b₁).2, (g b₂).2] at this
            exact Subtype.ext this
          have hScard : S.card = k := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe, B.2.1]
          let eBS : B.1 ≃ S := Equiv.ofBijective
            (fun b => ⟨(g b).1, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
            ⟨fun b₁ b₂ h => hginj (congrArg Subtype.val h),
             fun ⟨j, hj⟩ => by
               obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
               exact ⟨b, rfl⟩⟩
          have hSind : LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n)) := by
            have hcomp : (fun j : S => G.transpose (j : Fin n)) ∘ eBS = (fun b : B.1 => (b : V)) := by
              funext b
              exact (g b).2
            have h1 : LinearIndependent (ZMod 2) ((fun j : S => G.transpose (j : Fin n)) ∘ eBS) := by
              rw [hcomp]
              exact B.2.2
            exact (linearIndependent_equiv eBS).mp h1
          have hπ : π ⟨S, hScard, hSind⟩ = B := by
            apply Subtype.ext
            change S.image G.transpose = B.1
            rw [Finset.ext_iff]
            intro v
            constructor
            · intro hv
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
              rw [(g b).2]
              exact b.2
            · intro hv
              exact Finset.mem_image.mpr ⟨(g ⟨v, hv⟩).1,
                Finset.mem_image_of_mem (fun b : B.1 => (g b).1) (Finset.mem_univ (⟨v, hv⟩ : B.1)),
                (g ⟨v, hv⟩).2⟩
          ⟨⟨S, hScard, hSind⟩, hπ⟩
        left_inv := fun ⟨S, hπ⟩ => by
          apply Subtype.ext
          apply Subtype.ext
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
          constructor
          · rintro ⟨v, hv, h⟩
            have hmem : v ∈ S.1.image G.transpose := by
              have hBeq : S.1.image G.transpose = B.1 := congrArg (fun u : Unord => u.1) hπ
              rw [hBeq]
              exact hv
            exact h ▸ (Classical.choose_spec (Finset.mem_image.mp hmem)).1
          · intro hj
            have hBeq : S.1.image G.transpose = B.1 := congrArg (fun u : Unord => u.1) hπ
            have hvB : G.transpose j ∈ B.1 := hBeq ▸ Finset.mem_image_of_mem _ hj
            have hmem : G.transpose j ∈ S.1.image G.transpose := Finset.mem_image_of_mem _ hj
            refine ⟨G.transpose j, hvB, ?_⟩
            have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
            exact OMA.P_mo_234811.linearIndependent_injOn S.2.2 hspec.1 hj hspec.2
        right_inv := fun g => by
          funext b
          apply Subtype.ext
          have hSimg : (Finset.univ.image (fun b' : B.1 => (g b').1)).image G.transpose = B.1 := by
            rw [Finset.ext_iff]
            intro v
            constructor
            · intro hv
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hj
              rw [(g b').2]
              exact b'.2
            · intro hv
              exact Finset.mem_image.mpr ⟨(g ⟨v, hv⟩).1,
                Finset.mem_image_of_mem (fun b' : B.1 => (g b').1) (Finset.mem_univ (⟨v, hv⟩ : B.1)),
                (g ⟨v, hv⟩).2⟩
          have hmem : b.1 ∈ (Finset.univ.image (fun b' : B.1 => (g b').1)).image G.transpose := by
            rw [hSimg]
            exact b.2
          have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
          obtain ⟨b', _, hb'eq⟩ := Finset.mem_image.mp hspec.1
          have hb_eq : b' = b := by
            apply Subtype.ext
            have h1 := congrArg G.transpose hb'eq
            rw [(g b').2, hspec.2] at h1
            exact h1
          exact hb'eq.symm.trans (congrArg (fun x : B.1 => (g x).1) hb_eq) }
      rw [Fintype.card_congr E_fib, Fintype.card_pi]
      have hcard_b : ∀ b : B.1, Fintype.card {j : Fin n // G.transpose j = b.1} = q := by
        intro b
        have hb0 : b.1 ≠ 0 := B.2.2.ne_zero b
        exact hfiber_card ⟨b.1, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩
      simp_rw [hcard_b]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, B.2.1]
    have hcardℱ : Fintype.card ℱ = Fintype.card Unord * q ^ k := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv π), Fintype.card_sigma]
      simp_rw [hfib]
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    have hinfo_eq : OMA.S_mo_234811.infoSets G = Fintype.card ℱ := by
      unfold OMA.S_mo_234811.infoSets
      let s : Finset (Finset (Fin n)) := Finset.univ.filter (fun S : Finset (Fin n) =>
        S.card = k ∧ LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n)))
      have hs : (s : Set (Finset (Fin n))) = {S : Finset (Fin n) | S.card = k ∧
          LinearIndependent (ZMod 2) (fun j : S => G.transpose (j : Fin n))} := by
        ext S
        simp [s]
      rw [← hs, Set.ncard_coe_finset, ← Fintype.card_coe s]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun S => by simp [s])
    have hUnord_eq : (Fintype.card Unord : ℝ) = OMA.S_mo_234811.pgBases k := by
      have hfin : Module.finrank (ZMod 2) V = k := Module.finrank_fin_fun (ZMod 2)
      have hcu := OMA.P_mo_234811.card_unordIndep hfin
      have hnc : {B : Finset V | B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V))}.ncard =
          Fintype.card Unord := by
        let s : Finset (Finset V) := Finset.univ.filter (fun B : Finset V =>
          B.card = k ∧ LinearIndependent (ZMod 2) (fun v : B => (v : V)))
        have hs : (s : Set (Finset V)) = {B : Finset V | B.card = k ∧
            LinearIndependent (ZMod 2) (fun v : B => (v : V))} := by
          ext B
          simp [s]
        rw [← hs, Set.ncard_coe_finset, ← Fintype.card_coe s]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun B => by simp [s])
      rw [hnc] at hcu
      exact hcu
    have hdiv : (n : ℝ) / ((2 : ℝ) ^ k - 1) = (q : ℝ) := by
      have hm_real : (m : ℝ) = (2 : ℝ) ^ k - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]
        norm_num
      have hm_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        linarith
      have hnq_real : (n : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hnq
      rw [hnq_real, hm_real]
      field_simp [hm_ne]
    refine ⟨G, hrank, ?_⟩
    rw [hinfo_eq, hcardℱ, hdiv]
    push_cast
    rw [hUnord_eq]
