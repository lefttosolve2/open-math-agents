import OMAStatements.S_mo_193384
import Mathlib

namespace OMA.P193384
open MvPolynomial

abbrev R3 := MvPolynomial (Fin 3) ℚ

def A3 : Set (Fin 3 →₀ ℕ) :=
  {a | ∃ i j : Fin 3, i ≠ j ∧ a = Finsupp.single i 1 + Finsupp.single j 1}

noncomputable abbrev I3 : Ideal R3 := OMA.S_mo_193384.monomialIdeal ℚ 3 A3

def good2 (m : Fin 3 →₀ ℕ) : Prop := ∃ i j : Fin 3, i ≠ j ∧ 1 ≤ m i ∧ 1 ≤ m j

lemma good2_iff (m : Fin 3 →₀ ℕ) : good2 m ↔
    (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ (1 ≤ m 1 ∧ 1 ≤ m 2) ∨ (1 ≤ m 0 ∧ 1 ≤ m 2) := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, 1, by decide, h1, h2⟩
    · exact ⟨1, 2, by decide, h1, h2⟩
    · exact ⟨0, 2, by decide, h1, h2⟩

lemma pair_le (i j : Fin 3) (hij : i ≠ j) (m : Fin 3 →₀ ℕ) :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ m ↔ 1 ≤ m i ∧ 1 ≤ m j := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    simp [Finsupp.single_apply, hij, Ne.symm hij] at h1 h2
    omega
  · rintro ⟨h1, h2⟩ k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact absurd (hi.trans hj.symm) hij
    · subst hi; simp [hj]; omega
    · subst hj; simp [hi]; omega
    · simp [hi, hj]

lemma memI (p : R3) : p ∈ I3 ↔ ∀ m ∈ p.support, good2 m := by
  unfold I3 OMA.S_mo_193384.monomialIdeal
  rw [mem_ideal_span_monomial_image]
  apply forall₂_congr
  intro m _
  constructor
  · rintro ⟨a, ⟨i, j, hij, rfl⟩, hle⟩
    exact ⟨i, j, hij, (pair_le i j hij m).1 hle⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨_, ⟨i, j, hij, rfl⟩, (pair_le i j hij m).2 ⟨hi, hj⟩⟩

lemma mem_monomial (m : Fin 3 →₀ ℕ) (c : ℚ) (hc : c ≠ 0) : monomial m c ∈ I3 ↔ good2 m := by
  rw [memI, support_monomial, if_neg hc]
  simp

lemma X_not_mem (w : Fin 3) : (X w : R3) ∉ I3 := by
  rw [X, mem_monomial _ _ one_ne_zero]
  rintro ⟨i, j, hij, hi, hj⟩
  simp only [Finsupp.single_apply] at hi hj
  split_ifs at hi hj with h1 h2
  · exact hij (h1.symm.trans h2)
  all_goals omega

lemma memJ (J : Ideal R3) (m : I3) :
    m ∈ (J • ⊤ : Submodule R3 I3) ↔ (m : R3) ∈ J * I3 := by
  have key : (J • (⊤ : Submodule R3 I3)).map I3.subtype = J * I3 := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
  rw [← key, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨m, h, rfl⟩
  · rintro ⟨y, hy, hyeq⟩
    have : y = m := Subtype.ext hyeq
    rwa [← this]

lemma reg_iff (P : Submodule R3 I3) (r : R3) :
    IsSMulRegular (I3 ⧸ P) r ↔ ∀ m : I3, r • m ∈ P → m ∈ P := by
  constructor
  · intro h m hm
    have : r • (Submodule.Quotient.mk m : I3 ⧸ P) = r • 0 := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hm
    exact (Submodule.Quotient.mk_eq_zero P).1 (h this)
  · intro h a b hab
    induction a using Submodule.Quotient.induction_on with | _ a => ?_
    induction b using Submodule.Quotient.induction_on with | _ b => ?_
    simp only at hab
    rw [← sub_eq_zero] at hab ⊢
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero, ← smul_sub] at hab
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact h _ hab

lemma third (u v : Fin 3) : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
  revert u v; decide

noncomputable abbrev fX : R3 := X 0 + X 1 + X 2

lemma coeff_f_mul (n : Fin 3 →₀ ℕ) (h : R3) : coeff n (fX * h) =
    (if 0 ∈ n.support then coeff (n - Finsupp.single 0 1) h else 0) +
    (if 1 ∈ n.support then coeff (n - Finsupp.single 1 1) h else 0) +
    (if 2 ∈ n.support then coeff (n - Finsupp.single 2 1) h else 0) := by
  rw [add_mul, add_mul, coeff_add, coeff_add, coeff_X_mul', coeff_X_mul', coeff_X_mul']

lemma key (h : R3) (h1 : X 0 * h ∈ I3) (h2 : fX * h ∈ I3) : h ∈ I3 := by
  rw [memI] at h1 h2 ⊢
  intro n hn
  have hn' : coeff n h ≠ 0 := mem_support_iff.1 hn
  have g1 := h1 (Finsupp.single 0 1 + n) (by rw [mem_support_iff, coeff_X_mul]; exact hn')
  rw [good2_iff] at g1 ⊢
  simp [Finsupp.single_apply] at g1
  by_contra hc
  rcases Nat.eq_zero_or_pos (n 1) with hb | hb
  · -- then n 2 ≥ 1, n 0 = 0
    have hc2 : 1 ≤ n 2 := by omega
    have ha : n 0 = 0 := by omega
    have g2 := h2 (n + Finsupp.single 2 1) (by
      rw [mem_support_iff, coeff_f_mul]
      simp [Finsupp.mem_support_iff, Finsupp.single_apply, ha, hb]
      exact hn')
    rw [good2_iff] at g2
    simp [Finsupp.single_apply, ha, hb] at g2
  · have ha : n 0 = 0 := by omega
    have hc2 : n 2 = 0 := by omega
    have g2 := h2 (n + Finsupp.single 1 1) (by
      rw [mem_support_iff, coeff_f_mul]
      simp [Finsupp.mem_support_iff, Finsupp.single_apply, ha, hc2]
      exact hn')
    rw [good2_iff] at g2
    simp [Finsupp.single_apply, ha, hc2] at g2

lemma f_ne : fX ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0, 0]) h
  simp at this

lemma X0_ndvd : ¬ (X 0 : R3) ∣ fX := by
  rintro ⟨q, hq⟩
  have := congrArg (eval ![0, 1, 0]) hq
  simp at this

lemma reg0 : ∀ m : I3, fX • m ∈ ((⊥ : Ideal R3) • ⊤ : Submodule R3 I3) →
    m ∈ ((⊥ : Ideal R3) • ⊤ : Submodule R3 I3) := by
  intro m hm
  rw [memJ] at hm ⊢
  simp only [Ideal.bot_mul, Ideal.mem_bot, Submodule.coe_smul, smul_eq_mul] at hm ⊢
  exact (mul_eq_zero.1 hm).resolve_left f_ne

lemma reg1 : ∀ m : I3, (X 0 : R3) • m ∈ (Ideal.span {fX} • ⊤ : Submodule R3 I3) →
    m ∈ (Ideal.span {fX} • ⊤ : Submodule R3 I3) := by
  intro m hm
  rw [memJ] at hm ⊢
  rw [Ideal.mem_span_singleton_mul] at hm ⊢
  obtain ⟨g, hg, hfg⟩ := hm
  simp only [Submodule.coe_smul, smul_eq_mul] at hfg
  have hd : (X 0 : R3) ∣ fX * g := ⟨m, hfg⟩
  rcases (X_prime (i := (0 : Fin 3)) (R := ℚ)).dvd_or_dvd hd with hd | ⟨q, rfl⟩
  · exact absurd hd X0_ndvd
  · have hmq : (m : R3) = fX * q := by
      have : (X 0 : R3) * (fX * q) = X 0 * (m : R3) := by rw [← hfg]; ring
      exact (mul_left_cancel₀ (X_ne_zero (R := ℚ) (0 : Fin 3)) this).symm
    refine ⟨q, key q hg (hmq ▸ m.2), hmq.symm⟩

noncomputable abbrev D3 : Ideal R3 :=
  Ideal.span ((fun s => monomial s (1 : ℚ)) '' {a : Fin 3 →₀ ℕ | 3 ≤ a 0 + a 1 + a 2})

lemma mulle : (Ideal.span (Set.range (X : Fin 3 → R3)) : Ideal R3) * I3 ≤ D3 := by
  unfold I3 OMA.S_mo_193384.monomialIdeal
  rw [Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨x, ⟨i, rfl⟩, y, ⟨a, ⟨p, q, hpq, rfl⟩, rfl⟩, rfl⟩
  apply Ideal.subset_span
  refine ⟨Finsupp.single i 1 + (Finsupp.single p 1 + Finsupp.single q 1), ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply]
    fin_cases i <;> fin_cases p <;> fin_cases q <;> simp_all
  · simp only [X, monomial_mul, one_mul]

lemma X01_not : (X 0 * X 1 : R3) ∉ D3 := by
  rw [X, X, monomial_mul, mem_ideal_span_monomial_image]
  intro h
  obtain ⟨a, ha, hle⟩ := h (Finsupp.single 0 1 + Finsupp.single 1 1)
    (by simp)
  simp only [Set.mem_ofPred_eq] at ha
  rw [Finsupp.le_def] at hle
  have e0 := hle 0
  have e1 := hle 1
  have e2 := hle 2
  simp [Finsupp.single_apply] at e0 e1 e2
  omega

lemma X01_mem : (X 0 * X 1 : R3) ∈ I3 := by
  rw [X, X, monomial_mul, mem_monomial _ _ (by norm_num), good2_iff]
  simp [Finsupp.single_apply]

lemma regular : RingTheory.Sequence.IsRegular I3 [fX, X 0] := by
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · match i, hi with
    | 0, _ =>
      rw [reg_iff]
      simpa using reg0
    | 1, _ =>
      rw [reg_iff]
      simpa using reg1
  · intro h
    have hm : (⟨X 0 * X 1, X01_mem⟩ : I3) ∈ (Ideal.ofList [fX, X 0] • ⊤ : Submodule R3 I3) :=
      h ▸ Submodule.mem_top
    rw [memJ] at hm
    have hJ : Ideal.ofList [fX, X 0] ≤ Ideal.span (Set.range (X : Fin 3 → R3)) := by
      simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, sup_le_iff,
        Ideal.span_singleton_le_iff_mem]
      refine ⟨?_, Ideal.subset_span ⟨0, rfl⟩⟩
      exact add_mem (add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩))
        (Ideal.subset_span ⟨2, rfl⟩)
    exact X01_not (mulle (Ideal.mul_mono_left hJ hm))

end OMA.P193384

open MvPolynomial OMA.P193384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193384.main) := by
  intro H
  have hsq : ∀ s ∈ A3, ∀ i, s i ≤ 1 := by
    rintro _ ⟨p, q, hpq, rfl⟩ i
    by_cases h1 : p = i
    · by_cases h2 : q = i
      · exact absurd (h1.trans h2.symm) hpq
      · simp [Finsupp.single_apply, h1, h2]
    · by_cases h2 : q = i
      · simp [Finsupp.single_apply, h1, h2]
      · simp [Finsupp.single_apply, h1, h2]
  have hmax : ∀ f ∈ [fX, X 0], f ∈ Ideal.span (Set.range (X : Fin 3 → R3)) := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact add_mem (add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩))
        (Ideal.subset_span ⟨2, rfl⟩)
    · exact Ideal.subset_span ⟨0, rfl⟩
  obtain ⟨ms, hlen, hmono, hreg⟩ := H ℚ 3 A3 hsq 2 ⟨[fX, X 0], rfl, hmax, regular⟩
  match ms, hlen, hmono, hreg with
  | [f1, f2], _, hmono, hreg =>
    obtain ⟨s, c, hs, hc, rfl⟩ := hmono f1 (by simp)
    obtain ⟨t, d, ht, hd, rfl⟩ := hmono f2 (by simp)
    have h1 : IsSMulRegular (I3 ⧸ (Ideal.ofList [monomial s c] • ⊤ : Submodule R3 I3))
        (monomial t d) := hreg.regular_mod_prev 1 (by simp)
    rw [reg_iff] at h1
    obtain ⟨u, hu⟩ : ∃ u, s u ≠ 0 := by
      by_contra h
      push Not at h
      exact hs (Finsupp.ext h)
    obtain ⟨v, hv⟩ : ∃ v, t v ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (Finsupp.ext h)
    obtain ⟨w, hwu, hwv⟩ := third u v
    have heI : monomial s c * X w ∈ I3 := by
      rw [X, monomial_mul, mem_monomial _ _ (by simpa using hc)]
      refine ⟨u, w, hwu.symm, ?_, ?_⟩ <;> simp [Finsupp.single_apply, hwu, hwu.symm] <;> omega
    have htI : monomial t d * X w ∈ I3 := by
      rw [X, monomial_mul, mem_monomial _ _ (by simpa using hd)]
      refine ⟨v, w, hwv.symm, ?_, ?_⟩ <;> simp [Finsupp.single_apply, hwv, hwv.symm] <;> omega
    have hmem := h1 ⟨_, heI⟩ (by
      rw [memJ, Ideal.ofList_singleton, Ideal.mem_span_singleton_mul]
      refine ⟨_, htI, ?_⟩
      simp only [Submodule.coe_smul, smul_eq_mul]
      ring)
    rw [memJ, Ideal.ofList_singleton, Ideal.mem_span_singleton_mul] at hmem
    obtain ⟨z, hz, hz'⟩ := hmem
    have hne : (monomial s c : R3) ≠ 0 := by simpa using hc
    have : z = X w := mul_left_cancel₀ hne hz'
    exact X_not_mem w (this ▸ hz)
