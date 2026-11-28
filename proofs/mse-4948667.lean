import OMAStatements.S_mse_4948667
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Countable

open scoped Polynomial

namespace OMA.Disproof_mse_4948667

private lemma rpow_inv_pow (y : ℝ) (hy : 0 ≤ y) (m : ℕ) :
    (y ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hm, Real.rpow_one]

private noncomputable def aVal (k m : ℕ) : ℝ :=
  ((2 * k : ℕ) : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))

private noncomputable def bVal (k m : ℕ) : ℝ :=
  (((2 * k : ℕ) : ℝ) + 1 / 2) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))

private lemma aVal_nonneg (k m : ℕ) : 0 ≤ aVal k m :=
  Real.rpow_nonneg (by positivity) _

private lemma bVal_nonneg (k m : ℕ) : 0 ≤ bVal k m :=
  Real.rpow_nonneg (by positivity) _

private lemma aVal_pow (k m : ℕ) : (aVal k m) ^ (m + 1) = ((2 * k : ℕ) : ℝ) :=
  rpow_inv_pow _ (by positivity) m

private lemma bVal_pow (k m : ℕ) : (bVal k m) ^ (m + 1) = ((2 * k : ℕ) : ℝ) + 1 / 2 :=
  rpow_inv_pow _ (by positivity) m

private lemma aVal_lt_bVal (k m : ℕ) : aVal k m < bVal k m := by
  apply lt_of_pow_lt_pow_left₀ (m + 1) (bVal_nonneg k m)
  rw [aVal_pow, bVal_pow]
  linarith

private noncomputable def kSeq (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 5
  | m + 1 => Nat.ceil ((aVal (kSeq f m) m) ^ (m + 2) / 2) + if f m then 1 else 0

private lemma aVal_kSeq_zero (f : ℕ → Bool) : aVal (kSeq f 0) 0 = 10 := by
  have h := aVal_pow (kSeq f 0) 0
  simpa [kSeq] using h

private lemma step_bounds (f : ℕ → Bool) (m : ℕ) (h10 : 10 ≤ aVal (kSeq f m) m) :
    aVal (kSeq f m) m ≤ aVal (kSeq f (m + 1)) (m + 1) ∧
    bVal (kSeq f (m + 1)) (m + 1) ≤ bVal (kSeq f m) m := by
  set a := aVal (kSeq f m) m
  set b := bVal (kSeq f m) m
  set k0 := Nat.ceil (a ^ (m + 2) / 2)
  set k' := kSeq f (m + 1)
  have ha0 : 0 ≤ a := aVal_nonneg _ _
  have hb0 : 0 ≤ b := bVal_nonneg _ _
  have hab : a ≤ b := le_of_lt (aVal_lt_bVal _ _)
  have hk'_eq : k' = k0 + if f m then 1 else 0 := rfl
  have hk0_le : a ^ (m + 2) / 2 ≤ (k0 : ℝ) := Nat.le_ceil _
  have hk0_lt : (k0 : ℝ) < a ^ (m + 2) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hleft : a ≤ aVal k' (m + 1) := by
    apply le_of_pow_le_pow_left₀ (n := m + 2) (by omega) (aVal_nonneg _ _)
    rw [aVal_pow]
    have hk0_le_k' : (k0 : ℝ) ≤ (k' : ℝ) := by
      rw [hk'_eq]
      norm_cast
      omega
    push_cast
    linarith
  have hright : bVal k' (m + 1) ≤ b := by
    apply le_of_pow_le_pow_left₀ (n := m + 2) (by omega) hb0
    rw [bVal_pow]
    have hk'_le : (k' : ℝ) ≤ (k0 : ℝ) + 1 := by
      rw [hk'_eq]
      cases f m <;> simp
    have hpow_diff : a ^ (m + 2) + 5 ≤ b ^ (m + 2) := by
      have hb_pow : b ^ (m + 2) = b * b ^ (m + 1) := by rw [pow_succ']
      have ha_pow : a ^ (m + 2) = a * a ^ (m + 1) := by rw [pow_succ']
      have hba : a * b ^ (m + 1) ≤ b * b ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hab (pow_nonneg hb0 _)
      have hdiff : b ^ (m + 1) - a ^ (m + 1) = 1 / 2 := by
        rw [aVal_pow, bVal_pow]
        ring
      have hmul : a * (b ^ (m + 1) - a ^ (m + 1)) ≥ 5 := by
        rw [hdiff]
        linarith
      linarith
    push_cast
    linarith
  exact ⟨hleft, hright⟩

private lemma aVal_ge_ten (f : ℕ → Bool) : ∀ m : ℕ, 10 ≤ aVal (kSeq f m) m
  | 0 => by rw [aVal_kSeq_zero]
  | m + 1 =>
    have hm := aVal_ge_ten f m
    le_trans hm (step_bounds f m hm).1

private lemma aVal_monotone (f : ℕ → Bool) : Monotone (fun m => aVal (kSeq f m) m) :=
  monotone_nat_of_le_succ fun m => (step_bounds f m (aVal_ge_ten f m)).1

private lemma bVal_antitone (f : ℕ → Bool) : Antitone (fun m => bVal (kSeq f m) m) :=
  antitone_nat_of_succ_le fun m => (step_bounds f m (aVal_ge_ten f m)).2

private lemma aVal_le_bVal_any (f : ℕ → Bool) (i j : ℕ) :
    aVal (kSeq f i) i ≤ bVal (kSeq f j) j := by
  calc aVal (kSeq f i) i
      ≤ aVal (kSeq f (max i j)) (max i j) := aVal_monotone f (le_max_left i j)
    _ ≤ bVal (kSeq f (max i j)) (max i j) := le_of_lt (aVal_lt_bVal _ _)
    _ ≤ bVal (kSeq f j) j := bVal_antitone f (le_max_right i j)

private noncomputable def alpha (f : ℕ → Bool) : ℝ :=
  sSup (Set.range (fun m => aVal (kSeq f m) m))

private lemma aVal_le_alpha (f : ℕ → Bool) (m : ℕ) : aVal (kSeq f m) m ≤ alpha f := by
  apply le_csSup
  · refine ⟨bVal (kSeq f 0) 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact aVal_le_bVal_any f i 0
  · exact ⟨m, rfl⟩

private lemma alpha_le_bVal (f : ℕ → Bool) (m : ℕ) : alpha f ≤ bVal (kSeq f m) m := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact aVal_le_bVal_any f i m

private lemma one_lt_alpha (f : ℕ → Bool) : 1 < alpha f := by
  have h1 : (10 : ℝ) = aVal (kSeq f 0) 0 := (aVal_kSeq_zero f).symm
  have h2 := aVal_le_alpha f 0
  linarith

private lemma floor_alpha_pow_even (f : ℕ → Bool) (m : ℕ) :
    Even ⌊(alpha f) ^ (m + 1)⌋ := by
  have ha0 : 0 ≤ aVal (kSeq f m) m := aVal_nonneg _ _
  have hα0 : 0 ≤ alpha f := le_trans ha0 (aVal_le_alpha f m)
  have hlo : ((2 * kSeq f m : ℕ) : ℝ) ≤ (alpha f) ^ (m + 1) := by
    rw [← aVal_pow (kSeq f m) m]
    exact pow_le_pow_left₀ ha0 (aVal_le_alpha f m) (m + 1)
  have hhi : (alpha f) ^ (m + 1) < ((2 * kSeq f m : ℕ) : ℝ) + 1 := by
    have h1 : (alpha f) ^ (m + 1) ≤ (bVal (kSeq f m) m) ^ (m + 1) :=
      pow_le_pow_left₀ hα0 (alpha_le_bVal f m) (m + 1)
    rw [bVal_pow] at h1
    linarith
  have hfl : ⌊(alpha f) ^ (m + 1)⌋ = ((2 * kSeq f m : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [hfl]
  exact ⟨(kSeq f m : ℤ), by push_cast; ring⟩

private lemma kSeq_congr {f g : ℕ → Bool} :
    ∀ m : ℕ, (∀ j < m, f j = g j) → kSeq f m = kSeq g m
  | 0, _ => rfl
  | m + 1, h => by
    have hm : kSeq f m = kSeq g m := kSeq_congr m (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hfm : f m = g m := h m (Nat.lt_succ_self m)
    simp only [kSeq, hm, hfm]

private lemma alpha_lt_of_first_diff {f g : ℕ → Bool} {m : ℕ}
    (heq : ∀ j < m, f j = g j) (hf : f m = false) (hg : g m = true) :
    alpha f < alpha g := by
  have hm : kSeq f m = kSeq g m := kSeq_congr m heq
  have hsep : bVal (kSeq f (m + 1)) (m + 1) < aVal (kSeq g (m + 1)) (m + 1) := by
    apply lt_of_pow_lt_pow_left₀ (m + 2) (aVal_nonneg _ _)
    rw [bVal_pow, aVal_pow]
    simp only [kSeq, hm, hf, hg, Bool.false_eq_true, ↓reduceIte]
    push_cast
    linarith
  exact lt_of_le_of_lt (alpha_le_bVal f (m + 1)) (lt_of_lt_of_le hsep (aVal_le_alpha g (m + 1)))

private lemma alpha_injective : Function.Injective alpha := by
  intro f g hfg
  by_contra hne
  have hex : ∃ m : ℕ, f m ≠ g m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  classical
  let m := Nat.find hex
  have hfm : f m ≠ g m := Nat.find_spec hex
  have hlt : ∀ j < m, f j = g j := fun j hj => by
    by_contra hne'
    exact Nat.find_min hex hj hne'
  cases hf : f m <;> cases hg : g m
  · exact hfm (by rw [hf, hg])
  · exact ne_of_lt (alpha_lt_of_first_diff hlt hf hg) hfg
  · exact ne_of_gt (alpha_lt_of_first_diff (fun j hj => (hlt j hj).symm) hg hf) hfg
  · exact hfm (by rw [hf, hg])

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(g n n)
  obtain ⟨n, hn⟩ := hg d
  have hnn := congr_fun hn n
  simp [d] at hnn

private lemma countable_int_poly : Countable ℤ[X] := by
  let toList : ℤ[X] → List ℤ := fun p => List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)
  refine Function.Injective.countable (f := toList) ?_
  intro p q h
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    have := congr_arg List.length h
    simpa [toList] using this
  have hdeg : p.natDegree = q.natDegree := Nat.succ.inj hlen
  ext n
  by_cases hn : n < p.natDegree + 1
  · have hq : n < q.natDegree + 1 := hdeg ▸ hn
    have hget : (toList p)[n]'(by simpa [toList] using hn) =
        (toList q)[n]'(by simpa [toList] using hq) := by
      simp [h]
    simpa only [toList, List.getElem_ofFn] using hget
  · have hp0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0, hq0]

private lemma countable_pisot : Set.Countable {x : ℝ | OMA.S_mse_4948667.IsPisot x} := by
  have : Countable ℤ[X] := countable_int_poly
  have hsub : {x : ℝ | OMA.S_mse_4948667.IsPisot x} ⊆
      ⋃ p : ℤ[X], if p.Monic then {x : ℝ | Polynomial.aeval x p = 0} else ∅ := by
    rintro x ⟨_, p, hmon, hroot, _⟩
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    simp [hmon, hroot]
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  split_ifs with hmon
  · have hq : (Polynomial.map (Int.castRingHom ℝ) p) ≠ 0 :=
      (hmon.map (Int.castRingHom ℝ)).ne_zero
    have hfin : {x : ℝ | Polynomial.aeval x p = 0}.Finite := by
      refine ((Polynomial.map (Int.castRingHom ℝ) p).roots.toFinset.finite_toSet).subset ?_
      intro x hx
      change Polynomial.aeval x p = 0 at hx
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hx
      change x ∈ (Polynomial.map (Int.castRingHom ℝ) p).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
      exact hx
    exact hfin.countable
  · exact Set.countable_empty

end OMA.Disproof_mse_4948667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4948667.main) := by
  intro hmain
  have hex : ∃ f : ℕ → Bool, ¬ OMA.S_mse_4948667.IsPisot (OMA.Disproof_mse_4948667.alpha f) := by
    by_contra hall
    push Not at hall
    have : Countable {x : ℝ | OMA.S_mse_4948667.IsPisot x} :=
      OMA.Disproof_mse_4948667.countable_pisot.to_subtype
    let g : (ℕ → Bool) → {x : ℝ | OMA.S_mse_4948667.IsPisot x} :=
      fun f => ⟨OMA.Disproof_mse_4948667.alpha f, hall f⟩
    have hg : Function.Injective g := fun f₁ f₂ h =>
      OMA.Disproof_mse_4948667.alpha_injective (congr_arg Subtype.val h)
    exact OMA.Disproof_mse_4948667.not_countable_nat_bool hg.countable
  obtain ⟨f, hnotpisot⟩ := hex
  have hodd := (hmain (OMA.Disproof_mse_4948667.alpha f)
    (OMA.Disproof_mse_4948667.one_lt_alpha f) hnotpisot).2
  have hsub : {m : ℤ | Odd m ∧ ∃ n : ℕ, ⌊(OMA.Disproof_mse_4948667.alpha f) ^ n⌋ = m} ⊆ {1} := by
    rintro m ⟨hm_odd, n, rfl⟩
    cases n with
    | zero =>
      simp
    | succ k =>
      exfalso
      exact (Int.not_even_iff_odd.mpr hm_odd) (OMA.Disproof_mse_4948667.floor_alpha_pow_even f k)
  exact hodd ((Set.finite_singleton (1 : ℤ)).subset hsub)
