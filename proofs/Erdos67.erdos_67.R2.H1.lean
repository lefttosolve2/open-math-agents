import OMAReductions.R_Erdos67_erdos_67_R2
import Mathlib

namespace Erdos67H1

open Filter
open scoped Classical

local instance : Semigroup (Ultrafilter PNat) := Ultrafilter.semigroup

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sum_Icc_2 (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 2, h k = h 1 + h 2 := by
  have heq : Finset.Icc 1 2 = {1, 2} := by decide
  rw [heq]
  simp

private lemma sum_Icc_4 (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 4, h k = h 1 + h 2 + h 3 + h 4 := by
  have heq : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [heq]
  simp [add_assoc]

private lemma sum_Icc_6 (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 6, h k = h 1 + h 2 + h 3 + h 4 + h 5 + h 6 := by
  have heq : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [heq]
  simp [add_assoc]

private lemma sum_Icc_8 (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 8, h k = h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 := by
  have heq : Finset.Icc 1 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [heq]
  simp [add_assoc]

private lemma sum_Icc_10 (h : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 10, h k =
      h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 + h 10 := by
  have heq : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [heq]
  simp [add_assoc]

private lemma two_le_bound (f : ℕ → Bool) (C : ℝ)
    (hb : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if f (k * d) then (1 : ℝ) else -1)| ≤ C) :
    2 ≤ C := by
  by_contra hlt
  have hC : C < 2 := not_le.mp hlt
  have hmul2 : ∀ d : ℕ, 0 < d → f (2 * d) = !f d := by
    intro d hd
    have h2 := hb d 2 hd (by omega)
    change |∑ k ∈ Finset.Icc 1 2, sgn (f (k * d))| ≤ C at h2
    rw [sum_Icc_2, one_mul] at h2
    cases hfd : f d <;> cases hf2d : f (2 * d) <;> simp [sgn, hfd, hf2d] at h2 ⊢ <;> norm_num at h2 <;> linarith
  have hf2 : f 2 = !f 1 := hmul2 1 (by omega)
  have hf4 : f 4 = f 1 := by simpa [hf2] using hmul2 2 (by omega)
  have hf8 : f 8 = !f 1 := by simpa [hf4] using hmul2 4 (by omega)
  have hf6 : f 6 = !f 3 := hmul2 3 (by omega)
  have hf12 : f 12 = f 3 := by simpa [hf6] using hmul2 6 (by omega)
  have hf10 : f 10 = !f 5 := hmul2 5 (by omega)
  have hb14 := hb 1 4 (by omega) (by omega)
  change |∑ k ∈ Finset.Icc 1 4, sgn (f (k * 1))| ≤ C at hb14
  rw [sum_Icc_4] at hb14
  simp only [mul_one] at hb14
  have hf3 : f 3 = !f 1 := by
    cases h1 : f 1 <;> cases h3 : f 3 <;> simp [sgn, hf2, hf4, h1, h3] at hb14 ⊢ <;> norm_num at hb14 <;> linarith
  have hb16 := hb 1 6 (by omega) (by omega)
  change |∑ k ∈ Finset.Icc 1 6, sgn (f (k * 1))| ≤ C at hb16
  rw [sum_Icc_6] at hb16
  simp only [mul_one] at hb16
  have hf5 : f 5 = !f 1 := by
    cases h1 : f 1 <;> cases h5 : f 5 <;> simp [sgn, hf2, hf3, hf4, hf6, h1, h5] at hb16 ⊢ <;> norm_num at hb16 <;> linarith
  have hb18 := hb 1 8 (by omega) (by omega)
  change |∑ k ∈ Finset.Icc 1 8, sgn (f (k * 1))| ≤ C at hb18
  rw [sum_Icc_8] at hb18
  simp only [mul_one] at hb18
  have hf7 : f 7 = f 1 := by
    cases h1 : f 1 <;> cases h7 : f 7 <;> simp [sgn, hf2, hf3, hf4, hf5, hf6, hf8, h1, h7] at hb18 ⊢ <;> norm_num at hb18 <;> linarith
  have hb110 := hb 1 10 (by omega) (by omega)
  change |∑ k ∈ Finset.Icc 1 10, sgn (f (k * 1))| ≤ C at hb110
  rw [sum_Icc_10] at hb110
  simp only [mul_one] at hb110
  have hf9 : f 9 = !f 1 := by
    cases h1 : f 1 <;> cases h9 : f 9 <;>
      simp [sgn, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf10, h1, h9] at hb110 ⊢ <;>
      norm_num at hb110 <;> linarith
  have hb34 := hb 3 4 (by omega) (by omega)
  change |∑ k ∈ Finset.Icc 1 4, sgn (f (k * 3))| ≤ C at hb34
  rw [sum_Icc_4] at hb34
  simp only [show 1 * 3 = 3 by rfl, show 2 * 3 = 6 by rfl,
    show 3 * 3 = 9 by rfl, show 4 * 3 = 12 by rfl] at hb34
  cases h1 : f 1 <;> simp [sgn, hf3, hf6, hf9, hf12, h1] at hb34 <;> norm_num at hb34 <;> linarith

private def divSet (n : ℕ) : Set PNat :=
  { m : PNat | n + 2 ≤ (m : ℕ) ∧ (n + 1).factorial ∣ (m : ℕ) }

private lemma exists_idempotent_divUltrafilter :
    ∃ U : Ultrafilter PNat, U * U = U ∧ ∀ n : ℕ, divSet n ∈ U := by
  let S : Set (Ultrafilter PNat) := ⋂ n : ℕ, { U : Ultrafilter PNat | ∀ᶠ m in U, m ∈ divSet n }
  have hne : S.Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n U hU
      exact Filter.mem_of_superset hU fun m hm =>
        ⟨(Nat.le_succ (n + 2)).trans hm.1,
          dvd_trans (Nat.factorial_dvd_factorial (Nat.le_succ (n + 1))) hm.2⟩
    · intro n
      let m₀ : PNat := ⟨(n + 2) * (n + 1).factorial,
        Nat.mul_pos (by omega) (Nat.factorial_pos (n + 1))⟩
      have hm₀ : m₀ ∈ divSet n :=
        ⟨Nat.le_mul_of_pos_right (n + 2) (Nat.factorial_pos (n + 1)),
          dvd_mul_left (n + 1).factorial (n + 2)⟩
      exact ⟨pure m₀, mem_pure.mpr hm₀⟩
    · exact (ultrafilter_isClosed_basic (divSet 0)).isCompact
    · intro n
      exact ultrafilter_isClosed_basic (divSet n)
  have hcomp : IsCompact S :=
    (isClosed_iInter fun n => ultrafilter_isClosed_basic (divSet n)).isCompact
  have hmul : ∀ U ∈ S, ∀ V ∈ S, U * V ∈ S := by
    intro U _ V hV
    rw [Set.mem_iInter] at hV ⊢
    intro n
    rw [Set.mem_ofPred_eq, Ultrafilter.eventually_mul]
    refine Filter.Eventually.of_forall fun m => (hV n).mono fun m' hm' => ?_
    refine ⟨?_, ?_⟩
    · have hm1 : 1 ≤ (m : ℕ) := m.pos
      have hprod : 1 * (n + 2) ≤ (m : ℕ) * (m' : ℕ) := Nat.mul_le_mul hm1 hm'.1
      rw [one_mul, ← PNat.mul_coe] at hprod
      exact hprod
    · rw [PNat.mul_coe]
      exact dvd_trans hm'.2 (dvd_mul_left (m' : ℕ) (m : ℕ))
  obtain ⟨U, hUS, hU_idem⟩ :=
    exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left S hne hcomp hmul
  refine ⟨U, hU_idem, fun n => ?_⟩
  exact Set.mem_iInter.mp hUS n

private lemma divisible_large_mem {U : Ultrafilter PNat}
    (hU : ∀ n : ℕ, divSet n ∈ U) (M D : ℕ) (hD : 0 < D) :
    { s : PNat | M ≤ (s : ℕ) ∧ D ∣ (s : ℕ) } ∈ U := by
  let N := max M D
  refine Filter.mem_of_superset (hU N) fun s hs => ?_
  have hMN : M ≤ N := le_max_left M D
  have hDN : D ≤ N + 1 := (le_max_right M D).trans (Nat.le_succ N)
  have hs1 : N + 2 ≤ (s : ℕ) := hs.1
  exact ⟨by omega, dvd_trans (Nat.dvd_factorial hD hDN) hs.2⟩

private noncomputable def bSeq (next : ℕ → (ℕ → PNat) → PNat) : ℕ → (ℕ → PNat)
  | 0 => fun _ => 1
  | j + 1 => Function.update (bSeq next j) j (next j (bSeq next j))

private lemma bSeq_lt (next : ℕ → (ℕ → PNat) → PNat) :
    ∀ (j i : ℕ), i < j → bSeq next j i = next i (bSeq next i)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, i, hi => by
    by_cases hij : i = j
    · subst hij
      simp [bSeq]
    · have hlt : i < j := by omega
      rw [bSeq, Function.update_of_ne hij, bSeq_lt next j i hlt]

theorem prove_H1 : OMA.R_Erdos67_erdos_67_R2.H1 := by
  intro f C hb
  refine ⟨two_le_bound f C hb, ?_⟩
  obtain ⟨U, hU_idem, hU_div⟩ := exists_idempotent_divUltrafilter
  let raw : ℕ → Bool := fun n => decide ({ t : PNat | f (n * (t : ℕ)) = true } ∈ U)
  let g : ℕ → Bool := fun n => raw n == raw 1
  have hg1 : g 1 = true := by
    dsimp [g]; cases raw 1 <;> rfl
  have hg_eq_iff : ∀ a b : ℕ, (g a = g b) ↔ (raw a = raw b) := by
    intro a b
    dsimp [g]
    cases raw 1 <;> cases raw a <;> cases raw b <;> decide
  have hT : ∀ n : ℕ, { t : PNat | f (n * (t : ℕ)) = raw n } ∈ U := by
    intro n
    let St : Set PNat := { t : PNat | f (n * (t : ℕ)) = true }
    by_cases hmem : St ∈ U
    · have hr : raw n = true := decide_eq_true hmem
      simpa [hr] using hmem
    · have hr : raw n = false := decide_eq_false hmem
      have hc : Stᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hmem
      refine Filter.mem_of_superset hc fun t ht => ?_
      rw [hr]
      exact Bool.eq_false_iff.mpr ht
  have hg_bound : ∀ d m : ℕ, 0 < d → 0 < m →
      |∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)| ≤ C := by
    intro d m hd hm
    have hInter :
        (⋂ k ∈ Finset.Icc 1 m, { t : PNat | f ((k * d) * (t : ℕ)) = raw (k * d) }) ∈ U :=
      (Filter.biInter_finset_mem (Finset.Icc 1 m)).mpr fun k _ => hT (k * d)
    obtain ⟨t₀, ht₀⟩ := Ultrafilter.nonempty_of_mem hInter
    have ht₀_k : ∀ k ∈ Finset.Icc 1 m, raw (k * d) = f (k * (d * (t₀ : ℕ))) := by
      intro k hk
      have h1 := Set.mem_iInter₂.mp ht₀ k hk
      dsimp at h1
      rw [mul_assoc] at h1
      exact h1.symm
    have hd' : 0 < d * (t₀ : ℕ) := Nat.mul_pos hd t₀.pos
    have hbase := hb (d * (t₀ : ℕ)) m hd' hm
    cases hr1 : raw 1
    · have hneg : (∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)) =
          - (∑ k ∈ Finset.Icc 1 m, (if f (k * (d * (t₀ : ℕ))) then (1 : ℝ) else -1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [g, hr1, ht₀_k k hk]
        cases f (k * (d * (t₀ : ℕ))) <;> norm_num
      rw [hneg, abs_neg]
      exact hbase
    · have heq : (∑ k ∈ Finset.Icc 1 m, (if g (k * d) then (1 : ℝ) else -1)) =
          ∑ k ∈ Finset.Icc 1 m, (if f (k * (d * (t₀ : ℕ))) then (1 : ℝ) else -1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [g, hr1, ht₀_k k hk]
        cases f (k * (d * (t₀ : ℕ))) <;> norm_num
      rw [heq]
      exact hbase
  let A : ℕ → Set PNat := fun n => { s : PNat | g (n * (s : ℕ)) = g n }
  have hA : ∀ n : ℕ, A n ∈ U := by
    intro n
    have hTn : ∀ᶠ m in U, m ∈ { t : PNat | f (n * (t : ℕ)) = raw n } := hT n
    rw [← hU_idem, Ultrafilter.eventually_mul] at hTn
    refine Filter.mem_of_superset hTn fun s hs => ?_
    have hs' : { t : PNat | f ((n * (s : ℕ)) * (t : ℕ)) = raw n } ∈ U := by
      refine Filter.mem_of_superset hs fun t ht => ?_
      change f (n * ((s * t : PNat) : ℕ)) = raw n at ht
      change f ((n * (s : ℕ)) * (t : ℕ)) = raw n
      rw [mul_assoc, ← PNat.mul_coe]
      exact ht
    obtain ⟨t₁, ht₁_a, ht₁_b⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hs' (hT (n * (s : ℕ))))
    dsimp at ht₁_a ht₁_b
    have hraw_eq : raw (n * (s : ℕ)) = raw n := ht₁_b.symm.trans ht₁_a
    exact (hg_eq_iff (n * (s : ℕ)) n).mpr hraw_eq
  -- Clause 3
  have hClause3 : ∀ F : Finset ℕ, ∀ D : ℕ, 0 < D → ∃ b : ℕ → ℕ,
      (∀ j, 2 ≤ b j ∧ D ∣ b j) ∧
      ∀ J : Finset ℕ, J.Nonempty → ∀ n ∈ F, g (n * ∏ j ∈ J, b j) = g n := by
    intro F D hD
    let W3 : ℕ → (ℕ → PNat) → Set PNat := fun j cur =>
      { s : PNat | 2 ≤ (s : ℕ) ∧ D ∣ (s : ℕ) } ∩
        (⋂ n ∈ F, ⋂ I ∈ (Finset.range j).powerset, A (n * ∏ i ∈ I, (cur i : ℕ)))
    have hW3 : ∀ j cur, W3 j cur ∈ U := by
      intro j cur
      refine Filter.inter_mem (divisible_large_mem hU_div 2 D hD) ?_
      refine (Filter.biInter_finset_mem F).mpr fun n _ => ?_
      exact (Filter.biInter_finset_mem (Finset.range j).powerset).mpr fun I _ => hA _
    let next3 : ℕ → (ℕ → PNat) → PNat := fun j cur =>
      (Ultrafilter.nonempty_of_mem (hW3 j cur)).some
    let bp : ℕ → PNat := fun j => next3 j (bSeq next3 j)
    have hbp_mem : ∀ j, bp j ∈ W3 j (bSeq next3 j) := fun j =>
      (Ultrafilter.nonempty_of_mem (hW3 j (bSeq next3 j))).some_mem
    refine ⟨fun j => (bp j : ℕ), fun j => (hbp_mem j).1, ?_⟩
    have hall : ∀ (c : ℕ) (J : Finset ℕ), J.card ≤ c →
        ∀ n ∈ F, g (n * ∏ j ∈ J, (bp j : ℕ)) = g n := by
      intro c
      induction c with
      | zero =>
        intro J hcard n _
        have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        simp [hJ0]
      | succ c ih =>
        intro J hcard n hnF
        rcases J.eq_empty_or_nonempty with rfl | hJne
        · simp
        · let k := J.max' hJne
          have hkJ : k ∈ J := J.max'_mem hJne
          let I := J.erase k
          have hI_sub : I ∈ (Finset.range k).powerset := by
            rw [Finset.mem_powerset]
            intro i hi
            rcases Finset.mem_erase.mp hi with ⟨hne, hiJ⟩
            exact Finset.mem_range.mpr (lt_of_le_of_ne (J.le_max' i hiJ) hne)
          have hprod_eq : (∏ i ∈ I, (bSeq next3 k i : ℕ)) = ∏ i ∈ I, (bp i : ℕ) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hik : i < k := Finset.mem_range.mp (Finset.mem_powerset.mp hI_sub hi)
            rw [bSeq_lt next3 k i hik]
          have hmemA : bp k ∈ A (n * ∏ i ∈ I, (bp i : ℕ)) := by
            have h2 := Set.mem_iInter₂.mp (Set.mem_iInter₂.mp (hbp_mem k).2 n hnF) I hI_sub
            rwa [hprod_eq] at h2
          have hsplit : (∏ j ∈ J, (bp j : ℕ)) = (∏ i ∈ I, (bp i : ℕ)) * (bp k : ℕ) := by
            rw [mul_comm]
            exact (Finset.mul_prod_erase J (fun j => (bp j : ℕ)) hkJ).symm
          have hcard_lt : I.card < J.card := Finset.card_erase_lt_of_mem hkJ
          calc g (n * ∏ j ∈ J, (bp j : ℕ))
              = g ((n * ∏ i ∈ I, (bp i : ℕ)) * (bp k : ℕ)) := by rw [hsplit, mul_assoc]
            _ = g (n * ∏ i ∈ I, (bp i : ℕ)) := hmemA
            _ = g n := ih I (by omega) n hnF
    intro J _ n hnF
    exact hall J.card J le_rfl n hnF
  -- Clause 4
  have hClause4 : ∃ b : ℕ → ℕ,
      (∀ j, 2 * (∏ i ∈ Finset.range j, b i) ≤ b j ∧ (j + 1).factorial ∣ b j) ∧
      ∀ (n : ℕ) (J : Finset ℕ), (∀ j ∈ J, n ≤ j + 1) → g (n * ∏ j ∈ J, b j) = g n := by
    let W4 : ℕ → (ℕ → PNat) → Set PNat := fun j cur =>
      { s : PNat | 2 * (∏ i ∈ Finset.range j, (cur i : ℕ)) ≤ (s : ℕ) ∧
          (j + 1).factorial ∣ (s : ℕ) } ∩
        (⋂ n ∈ Finset.Icc 1 (j + 1), ⋂ I ∈ (Finset.range j).powerset,
          A (n * ∏ i ∈ I, (cur i : ℕ)))
    have hW4 : ∀ j cur, W4 j cur ∈ U := by
      intro j cur
      refine Filter.inter_mem
        (divisible_large_mem hU_div (2 * ∏ i ∈ Finset.range j, (cur i : ℕ))
          (j + 1).factorial (Nat.factorial_pos (j + 1))) ?_
      refine (Filter.biInter_finset_mem (Finset.Icc 1 (j + 1))).mpr fun n _ => ?_
      exact (Filter.biInter_finset_mem (Finset.range j).powerset).mpr fun I _ => hA _
    let next4 : ℕ → (ℕ → PNat) → PNat := fun j cur =>
      (Ultrafilter.nonempty_of_mem (hW4 j cur)).some
    let bp : ℕ → PNat := fun j => next4 j (bSeq next4 j)
    have hbp_mem : ∀ j, bp j ∈ W4 j (bSeq next4 j) := fun j =>
      (Ultrafilter.nonempty_of_mem (hW4 j (bSeq next4 j))).some_mem
    refine ⟨fun j => (bp j : ℕ), ?_, ?_⟩
    · intro j
      have h1 := (hbp_mem j).1
      have hprod_eq : (∏ i ∈ Finset.range j, (bSeq next4 j i : ℕ)) =
          ∏ i ∈ Finset.range j, (bp i : ℕ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [bSeq_lt next4 j i (Finset.mem_range.mp hi)]
      rwa [hprod_eq] at h1
    · intro n
      by_cases hn0 : n = 0
      · subst hn0; intro J _; simp
      · have hn_pos : 1 ≤ n := by omega
        have hall : ∀ (c : ℕ) (J : Finset ℕ), J.card ≤ c →
            (∀ j ∈ J, n ≤ j + 1) → g (n * ∏ j ∈ J, (bp j : ℕ)) = g n := by
          intro c
          induction c with
          | zero =>
            intro J hcard _
            have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
            simp [hJ0]
          | succ c ih =>
            intro J hcard hJ_bound
            rcases J.eq_empty_or_nonempty with rfl | hJne
            · simp
            · let k := J.max' hJne
              have hkJ : k ∈ J := J.max'_mem hJne
              have hnk : n ∈ Finset.Icc 1 (k + 1) :=
                Finset.mem_Icc.mpr ⟨hn_pos, hJ_bound k hkJ⟩
              let I := J.erase k
              have hI_sub : I ∈ (Finset.range k).powerset := by
                rw [Finset.mem_powerset]
                intro i hi
                rcases Finset.mem_erase.mp hi with ⟨hne, hiJ⟩
                exact Finset.mem_range.mpr (lt_of_le_of_ne (J.le_max' i hiJ) hne)
              have hprod_eq : (∏ i ∈ I, (bSeq next4 k i : ℕ)) = ∏ i ∈ I, (bp i : ℕ) := by
                refine Finset.prod_congr rfl fun i hi => ?_
                have hik : i < k := Finset.mem_range.mp (Finset.mem_powerset.mp hI_sub hi)
                rw [bSeq_lt next4 k i hik]
              have hmemA : bp k ∈ A (n * ∏ i ∈ I, (bp i : ℕ)) := by
                have h2 :=
                  Set.mem_iInter₂.mp (Set.mem_iInter₂.mp (hbp_mem k).2 n hnk) I hI_sub
                rwa [hprod_eq] at h2
              have hsplit : (∏ j ∈ J, (bp j : ℕ)) = (∏ i ∈ I, (bp i : ℕ)) * (bp k : ℕ) := by
                rw [mul_comm]
                exact (Finset.mul_prod_erase J (fun j => (bp j : ℕ)) hkJ).symm
              have hcard_lt : I.card < J.card := Finset.card_erase_lt_of_mem hkJ
              have hI_bound : ∀ j ∈ I, n ≤ j + 1 :=
                fun j hj => hJ_bound j (Finset.mem_of_mem_erase hj)
              calc g (n * ∏ j ∈ J, (bp j : ℕ))
                  = g ((n * ∏ i ∈ I, (bp i : ℕ)) * (bp k : ℕ)) := by rw [hsplit, mul_assoc]
                _ = g (n * ∏ i ∈ I, (bp i : ℕ)) := hmemA
                _ = g n := ih I (by omega) hI_bound
        intro J hJ_bound
        exact hall J.card J le_rfl hJ_bound
  exact ⟨g, hg1, hg_bound, hClause3, hClause4⟩

end Erdos67H1

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2.H1 :=
  Erdos67H1.prove_H1
