import OMAReductions.R_Erdos312_erdos_312_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
This reduces prime-denominator approximation to a finite inverse estimate at scale N.
The logarithmically weighted prime sum controls denominators of small multiplicity.
-/

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1

open scoped BigOperators

/-- The logarithmically weighted reciprocals of primes have a logarithmic upper bound. -/
def H1 : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p ≤ N) →
    ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ)

/-- A finite inverse problem. All denominators are at most N, outside the
first floor(log N) primes, and each occurs more than log p times. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ B : Multiset ℕ,
    (∀ p ∈ B, Nat.Prime p ∧ p ≤ N ∧ ⌊Real.log (N : ℝ)⌋₊ ≤ Nat.primeCounting' p ∧
      Real.log (p : ℝ) < B.count p ∧ B.count p < p) →
    ¬ (∃ S ≤ B, 1 - (N : ℝ)⁻¹ < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1) → (B.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ C * Real.log (N : ℝ)

section

private theorem hits_mono {A B : Multiset ℕ} {δ ε : ℝ} (h : (∃ S ≤ A, 1 - δ < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1))
    (hAB : A ≤ B) (hd : δ ≤ ε) : (∃ S ≤ B, 1 - ε < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1) := by
  obtain ⟨S, hS, h1, h2⟩ := h
  exact ⟨S, hS.trans hAB, (sub_le_sub_left hd 1).trans_lt h1, h2⟩

private theorem mass_by_count (A : Multiset ℕ) :
    (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum = ∑ p ∈ A.toFinset, (A.count p : ℝ) / p := by
  simpa [nsmul_eq_mul, div_eq_mul_inv] using
    Finset.sum_multiset_map_count A (fun p : ℕ => (p : ℝ)⁻¹)

private theorem mass_split (A : Multiset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    ((A.filter q).map (fun p : ℕ => (p : ℝ)⁻¹)).sum + ((A.filter fun p => ¬q p).map (fun p : ℕ => (p : ℝ)⁻¹)).sum = (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum := by
  simp only [← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]

private theorem pack (A : Multiset ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ p ∈ A, (p : ℝ)⁻¹ ≤ δ) (z : ℝ) (hz : 0 ≤ z) (hm : z ≤ (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum) :
    ∃ S ≤ A, z - δ < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ z := by
  induction A using Multiset.induction_on generalizing z with
  | empty =>
    simp at hm
    refine ⟨0, le_rfl, ?_, ?_⟩ <;> simp <;> linarith
  | cons p A ih =>
    by_cases h : z < (p : ℝ)⁻¹
    · refine ⟨0, Multiset.zero_le _, ?_, ?_⟩
      · have hp := hA p (Multiset.mem_cons_self _ _)
        simp
        linarith
      · simpa using hz
    · have hsum : ((p ::ₘ A).map (fun p : ℕ => (p : ℝ)⁻¹)).sum = (p : ℝ)⁻¹ + (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum := by simp
      rw [hsum] at hm
      obtain ⟨S, hs, hl, hu⟩ := ih
        (fun q hq => hA q (Multiset.mem_cons_of_mem hq))
        (z - (p : ℝ)⁻¹) (sub_nonneg.mpr (le_of_not_gt h)) (by linarith)
      refine ⟨p ::ₘ S, Multiset.cons_le_cons _ hs, ?_, ?_⟩ <;>
        simp only [Multiset.map_cons, Multiset.sum_cons] at * <;> linarith

private theorem first_primes_mass (A : Multiset ℕ) (r : ℕ)
    (props : ∀ p ∈ A, Nat.Prime p ∧ Nat.primeCounting' p < r ∧ A.count p < p) :
    (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ r := by
  have hcard : A.toFinset.card ≤ r := by
    rw [← Finset.card_range r]
    apply Finset.card_le_card_of_injOn Nat.primeCounting'
    · intro p hp
      exact Finset.mem_range.mpr (props p (Multiset.mem_toFinset.mp hp)).2.1
    · intro p hp q hq heq
      have pp := (props p (Multiset.mem_toFinset.mp hp)).1
      have pq := (props q (Multiset.mem_toFinset.mp hq)).1
      exact Nat.count_injective pp pq heq
  calc
    (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum = _ := mass_by_count A
    _ ≤ ∑ _p ∈ A.toFinset, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨pp, _, hc⟩ := props p (Multiset.mem_toFinset.mp hp)
      apply (div_le_iff₀ (Nat.cast_pos.mpr pp.pos : 0 < (p : ℝ))).mpr
      simpa using (Nat.cast_le.mpr hc.le : (A.count p : ℝ) ≤ p)
    _ ≤ (r : ℝ) := by simp; exact_mod_cast hcard

private theorem finite_bound (weight : H1) (C : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (heavy : ∀ B : Multiset ℕ,
      (∀ p ∈ B, Nat.Prime p ∧ p ≤ N ∧ ⌊Real.log (N : ℝ)⌋₊ ≤ Nat.primeCounting' p ∧
        Real.log (p : ℝ) < B.count p ∧ B.count p < p) →
      ¬ (∃ S ≤ B, 1 - (N : ℝ)⁻¹ < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1) → (B.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ C * Real.log (N : ℝ))
    (A : Multiset ℕ) (hA : ∀ p ∈ A, Nat.Prime p ∧ A.count p < p)
    (hmiss : ¬ (∃ S ≤ A, 1 - (N : ℝ)⁻¹ < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1)) :
    (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1 + (C + 3) * Real.log (N : ℝ) := by
  classical
  let X := Real.log (N : ℝ)
  let r := ⌊X⌋₊
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 ≤ X := Real.log_nonneg (by exact_mod_cast hN)
  let T := A.filter (fun p => N < p)
  let B := A.filter (fun p => ¬ N < p)
  have hTB : (T.map (fun p : ℕ => (p : ℝ)⁻¹)).sum + (B.map (fun p : ℕ => (p : ℝ)⁻¹)).sum = (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum := mass_split A _
  have hBA : B ≤ A := Multiset.filter_le _ _
  have bprops : ∀ p ∈ B, p.Prime ∧ p ≤ N ∧ B.count p < p := by
    intro p hp
    obtain ⟨hpa, hpn⟩ := Multiset.mem_filter.mp hp
    exact ⟨(hA p hpa).1, le_of_not_gt hpn,
      (Multiset.count_le_of_le p hBA).trans_lt (hA p hpa).2⟩
  have hT : (T.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1 := by
    by_contra! h
    have hw : ∀ p ∈ T, (p : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := by
      intro p hp
      exact inv_anti₀ hNpos (by exact_mod_cast (Multiset.mem_filter.mp hp).2.le)
    exact hmiss (hits_mono (pack T (inv_pos.mpr hNpos) hw 1 zero_le_one h.le)
      (Multiset.filter_le _ _) le_rfl)
  let q := fun p : ℕ => (B.count p : ℝ) ≤ Real.log (p : ℝ)
  let L := B.filter q
  let D := B.filter fun p => ¬q p
  have hLD : (L.map (fun p : ℕ => (p : ℝ)⁻¹)).sum + (D.map (fun p : ℕ => (p : ℝ)⁻¹)).sum = (B.map (fun p : ℕ => (p : ℝ)⁻¹)).sum := mass_split B _
  have hDB : D ≤ B := Multiset.filter_le _ _
  have hL : (L.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 2 * X := by
    rw [mass_by_count]
    apply le_trans _ (weight N hN L.toFinset (by
      intro p hp
      have hb := (bprops p (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)).1)
      exact ⟨hb.1, hb.2.1⟩))
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨_, hq⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hp)
    have hc : L.count p = B.count p := Multiset.count_filter_of_pos hq
    rw [hc]
    exact div_le_div_of_nonneg_right hq (by positivity)
  have dprops : ∀ p ∈ D, p.Prime ∧ p ≤ N ∧ Real.log (p : ℝ) < D.count p ∧ D.count p < p := by
    intro p hp
    obtain ⟨hb, hnq⟩ := Multiset.mem_filter.mp hp
    obtain ⟨pp, hpn, hc⟩ := bprops p hb
    have hdcount : D.count p = B.count p := Multiset.count_filter_of_pos hnq
    rw [hdcount]
    exact ⟨pp, hpn, lt_of_not_ge hnq, hc⟩
  let E := D.filter fun p => Nat.primeCounting' p < r
  let F := D.filter fun p => ¬Nat.primeCounting' p < r
  have hEF : (E.map (fun p : ℕ => (p : ℝ)⁻¹)).sum + (F.map (fun p : ℕ => (p : ℝ)⁻¹)).sum = (D.map (fun p : ℕ => (p : ℝ)⁻¹)).sum := mass_split D _
  have hFD : F ≤ D := Multiset.filter_le _ _
  have hE : (E.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ X := by
    apply le_trans (first_primes_mass E r _) (Nat.floor_le hX)
    intro p hp
    obtain ⟨hd, hpr⟩ := Multiset.mem_filter.mp hp
    have hd' := dprops p hd
    exact ⟨hd'.1, hpr, (Multiset.count_le_of_le p (Multiset.filter_le _ _)).trans_lt hd'.2.2.2⟩
  have hF : (F.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ C * X := by
    apply heavy F
    · intro p hp
      obtain ⟨hd, hpr⟩ := Multiset.mem_filter.mp hp
      obtain ⟨pp, hpn, hlog, hc⟩ := dprops p hd
      have hfcount : F.count p = D.count p := Multiset.count_filter_of_pos hpr
      rw [hfcount]
      exact ⟨pp, hpn, le_of_not_gt hpr, hlog, hc⟩
    · intro hf
      exact hmiss (hits_mono hf (hFD.trans (hDB.trans hBA)) le_rfl)
  change (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1 + (C + 3) * X
  linarith

end

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1.H1 := by
  intro weight h2
  obtain ⟨C, hC, heavy⟩ := h2
  let D := C + 4
  have hD : 4 ≤ D := by dsimp [D]; linarith
  have hDp : 0 < D := by linarith
  let c := (8 * D)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hcD : c * D = 1 / 8 := by dsimp [c]; field_simp
  refine ⟨c, hc, ?_⟩
  intro K hK A prime stable hmass
  change K < (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum at hmass
  change (∃ S ≤ A, 1 - (Real.exp (-(c*K))) < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1)
  have hkpos : 0 < K := by linarith
  have hweight : ∀ p ∈ A, (p : ℝ)⁻¹ ≤ 1/2 := by
    intro p hp
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (Nat.cast_le.mpr (prime p hp).two_le)
  by_cases hk : K ≤ 4 * D
  · have hck : c * K ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left hk hc.le
      nlinarith [hcD]
    have hhalf : (∃ S ≤ A, 1 - (1/2) < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1) :=
      pack A (by norm_num) hweight 1 zero_le_one (by linarith)
    exact hits_mono hhalf le_rfl (by linarith [Real.add_one_le_exp (-(c*K))])
  let N := ⌈Real.exp (c*K)⌉₊
  have he := Real.exp_pos (c*K)
  have hge : 1 ≤ Real.exp (c*K) := Real.one_le_exp (by positivity)
  have heN : Real.exp (c*K) ≤ (N : ℝ) := Nat.le_ceil _
  have hN : 1 ≤ N := by exact_mod_cast hge.trans heN
  have hinv : (N : ℝ)⁻¹ ≤ Real.exp (-(c*K)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ he heN
  by_contra miss
  have hmiss : ¬ (∃ S ≤ A, 1 - (N : ℝ)⁻¹ < (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum
        ∧ (S.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1) := fun h => miss (hits_mono h le_rfl hinv)
  have hb := finite_bound weight C N hN (heavy N hN) A
    (fun p hp => ⟨prime p hp, stable p hp p (prime p hp) (dvd_refl p)⟩) hmiss
  have hn : (N : ℝ) ≤ 2 * Real.exp (c*K) := by
    have hr : (N : ℝ) < Real.exp (c*K) + 1 := Nat.ceil_lt_add_one he.le
    linarith
  have hlog : Real.log (N : ℝ) ≤ 1 + c*K := by
    have hl := Real.log_le_log (he.trans_le heN) hn
    rw [Real.log_mul (by norm_num) he.ne', Real.log_exp] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have bound : (A.map (fun p : ℕ => (p : ℝ)⁻¹)).sum ≤ 1 + D * (1 + c*K) := calc
    _ ≤ 1 + (C + 3) * Real.log (N : ℝ) := hb
    _ ≤ 1 + D * Real.log (N : ℝ) := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ hlog0
      dsimp [D]; linarith
    _ ≤ _ := by gcongr
  have hterm : D * (c*K) = K/8 := by
    calc
      _ = (c*D)*K := by ring
      _ = _ := by rw [hcD]; ring
  rw [mul_add, mul_one, hterm] at bound
  linarith

end OMA.R_Erdos312_erdos_312_R1_H1_R1
