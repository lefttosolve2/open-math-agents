import OMAStatements.S_mo_432968

open scoped BigOperators
open OMA.S_mo_432968

namespace OMA.Mo432968Proof

private lemma sum_deg_pos {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {s : Finset (Fin n)} (hs : s ≠ ∅) : 0 < ∑ j ∈ s, (d j : ℝ) := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  exact Finset.sum_pos (fun j _ => Nat.cast_pos.mpr (hd j)) ⟨i, hi⟩

private lemma expected_mono {n : ℕ} (d : Fin n → ℕ) {f g : Finset (Fin n) → ℝ}
    (hfg : ∀ s, f s ≤ g s) (q : ℕ) (s : Finset (Fin n)) :
    expected d f q s ≤ expected d g q s := by
  induction q generalizing s with
  | zero => exact hfg s
  | succ q ih =>
    simp only [expected]
    split_ifs with hs
    · exact hfg ∅
    · apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left (ih (s.erase i))
      exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)

private lemma expected_const {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (c : ℝ) (q : ℕ) (s : Finset (Fin n)) :
    expected d (fun _ => c) q s = c := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [expected]
    split_ifs with hs
    · rfl
    · have hD : ∑ j ∈ s, (d j : ℝ) ≠ 0 := ne_of_gt (sum_deg_pos hd hs)
      simp_rw [ih, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_inv_cancel₀ hD, one_mul]

private lemma expected_add {n : ℕ} (d : Fin n → ℕ) (f g : Finset (Fin n) → ℝ)
    (q : ℕ) (s : Finset (Fin n)) :
    expected d (fun t => f t + g t) q s = expected d f q s + expected d g q s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [expected]
    split_ifs with hs
    · rfl
    · simp_rw [ih, mul_add, Finset.sum_add_distrib]

private lemma expected_mul_left {n : ℕ} (d : Fin n → ℕ) (c : ℝ) (f : Finset (Fin n) → ℝ)
    (q : ℕ) (s : Finset (Fin n)) :
    expected d (fun t => c * f t) q s = c * expected d f q s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    simp only [expected]
    split_ifs with hs
    · rfl
    · simp_rw [ih, ← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]

private lemma expected_sum {n : ℕ} {ι : Type*} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (A : Finset ι) (F : ι → Finset (Fin n) → ℝ) (q : ℕ) (s : Finset (Fin n)) :
    expected d (fun t => ∑ i ∈ A, F i t) q s = ∑ i ∈ A, expected d (F i) q s := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact expected_const hd 0 q s
  | insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expected_add, ih]

private def ind {n : ℕ} (k : Fin n) (t : Finset (Fin n)) : ℝ :=
  if k ∈ t then 1 else 0

private lemma expected_ind_le {n : ℕ} {d : Fin n → ℕ} {S : ℝ}
    (hd : ∀ i, 0 < d i) (hS : ∑ i : Fin n, (d i : ℝ) = S) (hSpos : 0 < S)
    (k : Fin n) (q : ℕ) (s : Finset (Fin n)) :
    expected d (ind k) q s ≤ (if k ∈ s then 1 else 0) * (1 - (d k : ℝ) / S) ^ q := by
  have hdk_le : (d k : ℝ) ≤ S := by
    rw [← hS]
    exact Finset.single_le_sum (f := fun i : Fin n => (d i : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ k)
  have hbase_nonneg : 0 ≤ 1 - (d k : ℝ) / S := by
    have hdiv : (d k : ℝ) / S ≤ 1 := (div_le_one hSpos).mpr hdk_le
    linarith
  induction q generalizing s with
  | zero =>
    simp [expected, ind]
  | succ q ih =>
    simp only [expected]
    by_cases hs : s = ∅
    · rw [if_pos hs, hs]
      simp [ind]
    · rw [if_neg hs]
      by_cases hk : k ∈ s
      · rw [if_pos hk, one_mul]
        have hDpos : 0 < ∑ j ∈ s, (d j : ℝ) := sum_deg_pos hd hs
        have hDle : ∑ j ∈ s, (d j : ℝ) ≤ S := by
          rw [← hS]
          exact Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.cast_nonneg _)
        rw [← Finset.add_sum_erase s _ hk]
        have htermk : ((d k : ℝ) / ∑ j ∈ s, (d j : ℝ)) * expected d (ind k) q (s.erase k) ≤ 0 := by
          have ihk := ih (s.erase k)
          simp only [Finset.notMem_erase, ↓reduceIte, zero_mul] at ihk
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos)) ihk
        have hrest :
            ∑ i ∈ s.erase k, ((d i : ℝ) / ∑ j ∈ s, (d j : ℝ)) * expected d (ind k) q (s.erase i) ≤
            (∑ i ∈ s.erase k, ((d i : ℝ) / ∑ j ∈ s, (d j : ℝ))) * (1 - (d k : ℝ) / S) ^ q := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i hi
          have hne : k ≠ i := (Finset.mem_erase.mp hi).1.symm
          have hki : k ∈ s.erase i := Finset.mem_erase.mpr ⟨hne, hk⟩
          have ihi := ih (s.erase i)
          simp only [hki, ↓reduceIte, one_mul] at ihi
          exact mul_le_mul_of_nonneg_left ihi
            (div_nonneg (Nat.cast_nonneg _) (le_of_lt hDpos))
        have hsum_er :
            ∑ i ∈ s.erase k, ((d i : ℝ) / ∑ j ∈ s, (d j : ℝ)) =
            1 - (d k : ℝ) / ∑ j ∈ s, (d j : ℝ) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          have hadd : (d k : ℝ) + ∑ i ∈ s.erase k, (d i : ℝ) = ∑ j ∈ s, (d j : ℝ) :=
            Finset.add_sum_erase s (fun j => (d j : ℝ)) hk
          have hDne : ∑ j ∈ s, (d j : ℝ) ≠ 0 := ne_of_gt hDpos
          rw [eq_sub_iff_add_eq, ← add_mul, add_comm, hadd, mul_inv_cancel₀ hDne]
        have hfrac : (d k : ℝ) / S ≤ (d k : ℝ) / ∑ j ∈ s, (d j : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDpos hDle
        have hfactor : 1 - (d k : ℝ) / ∑ j ∈ s, (d j : ℝ) ≤ 1 - (d k : ℝ) / S := by linarith
        calc
          ((d k : ℝ) / ∑ j ∈ s, (d j : ℝ)) * expected d (ind k) q (s.erase k) +
              ∑ i ∈ s.erase k, ((d i : ℝ) / ∑ j ∈ s, (d j : ℝ)) * expected d (ind k) q (s.erase i)
              ≤ 0 + (∑ i ∈ s.erase k, ((d i : ℝ) / ∑ j ∈ s, (d j : ℝ))) * (1 - (d k : ℝ) / S) ^ q :=
                add_le_add htermk hrest
          _ = (1 - (d k : ℝ) / ∑ j ∈ s, (d j : ℝ)) * (1 - (d k : ℝ) / S) ^ q := by
                rw [zero_add, hsum_er]
          _ ≤ (1 - (d k : ℝ) / S) * (1 - (d k : ℝ) / S) ^ q :=
                mul_le_mul_of_nonneg_right hfactor (pow_nonneg hbase_nonneg q)
          _ = (1 - (d k : ℝ) / S) ^ (q + 1) := by rw [pow_succ']
      · rw [if_neg hk, zero_mul]
        apply Finset.sum_nonpos
        intro i _
        have hki : k ∉ s.erase i := fun h => hk (Finset.mem_of_mem_erase h)
        have ihi := ih (s.erase i)
        simp only [hki, ↓reduceIte, zero_mul] at ihi
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)) ihi

private lemma topDegrees_le_pointwise {n : ℕ} (d : Fin n → ℕ) (m : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (t : Finset (Fin n)) :
    (topDegrees d m t : ℝ) ≤
      (m : ℝ) * L + ∑ i : Fin n, (if L < (d i : ℝ) then (d i : ℝ) else 0) * ind i t := by
  have hRHS_nonneg :
      0 ≤ (m : ℝ) * L + ∑ i : Fin n, (if L < (d i : ℝ) then (d i : ℝ) else 0) * ind i t := by
    apply add_nonneg (mul_nonneg (Nat.cast_nonneg m) hL)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg
    · split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    · simp only [ind]; split_ifs <;> norm_num
  rcases (t.powersetCard m).eq_empty_or_nonempty with hempty | hne
  · simp only [topDegrees, hempty, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
    exact hRHS_nonneg
  · obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup (t.powersetCard m) hne (fun u => ∑ i ∈ u, d i)
    rw [topDegrees, hsup, Nat.cast_sum]
    obtain ⟨hut, hucard⟩ := Finset.mem_powersetCard.mp hu
    have hstep1 : ∑ i ∈ u, (d i : ℝ) ≤ ∑ i ∈ u, (L + if L < (d i : ℝ) then (d i : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · linarith
      · linarith
    have hstep2 :
        ∑ i ∈ u, (L + if L < (d i : ℝ) then (d i : ℝ) else 0) =
        (m : ℝ) * L + ∑ i ∈ u, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hucard, nsmul_eq_mul]
    have hstep3 :
        ∑ i ∈ u, (if L < (d i : ℝ) then (d i : ℝ) else 0) ≤
        ∑ i ∈ t, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hut
      intro i _ _
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hstep4 :
        ∑ i ∈ t, (if L < (d i : ℝ) then (d i : ℝ) else 0) =
        ∑ i : Fin n, (if L < (d i : ℝ) then (d i : ℝ) else 0) * ind i t := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ t)]
      · apply Finset.sum_congr rfl
        intro i hi
        simp [ind, hi]
      · intro i _ hi
        simp [ind, hi]
    linarith

end OMA.Mo432968Proof

theorem OMA.solution : type_of% @OMA.S_mo_432968.main := by
  intro n q m d hn hm hqm hd hsum
  dsimp only
  set S : ℝ := 2 * ((n : ℝ) - 1)
  have hSpos : 0 < S := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [S]
    linarith
  have hSsum : ∑ i : Fin n, (d i : ℝ) = S := by
    have h1 : (∑ i : Fin n, (d i : ℝ)) = ((∑ i : Fin n, d i : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    rw [h1, hsum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpart1 : ∀ L : ℝ, 0 ≤ L →
      expected d (fun s => (topDegrees d m s : ℝ)) q Finset.univ ≤
        (m : ℝ) * L + S * Real.exp (-(q : ℝ) * L / S) := by
    intro L hL
    have h1 :
        expected d (fun s => (topDegrees d m s : ℝ)) q Finset.univ ≤
        expected d (fun s => (m : ℝ) * L +
          ∑ i : Fin n, (if L < (d i : ℝ) then (d i : ℝ) else 0) * OMA.Mo432968Proof.ind i s)
          q Finset.univ :=
      OMA.Mo432968Proof.expected_mono d (OMA.Mo432968Proof.topDegrees_le_pointwise d m hL)
        q Finset.univ
    rw [OMA.Mo432968Proof.expected_add, OMA.Mo432968Proof.expected_const hd,
      OMA.Mo432968Proof.expected_sum d hd] at h1
    have h2 :
        ∑ i : Fin n, expected d
            (fun s => (if L < (d i : ℝ) then (d i : ℝ) else 0) * OMA.Mo432968Proof.ind i s)
            q Finset.univ ≤
        S * Real.exp (-(q : ℝ) * L / S) := by
      calc
        ∑ i : Fin n, expected d
            (fun s => (if L < (d i : ℝ) then (d i : ℝ) else 0) * OMA.Mo432968Proof.ind i s)
            q Finset.univ
            ≤ ∑ i : Fin n, (d i : ℝ) * Real.exp (-(q : ℝ) * L / S) := by
              apply Finset.sum_le_sum
              intro i _
              rw [OMA.Mo432968Proof.expected_mul_left]
              split_ifs with hLi
              · have hind := OMA.Mo432968Proof.expected_ind_le hd hSsum hSpos i q Finset.univ
                simp only [Finset.mem_univ, ↓reduceIte, one_mul] at hind
                have hdi_le : (d i : ℝ) ≤ S := by
                  rw [← hSsum]
                  exact Finset.single_le_sum (f := fun j : Fin n => (d j : ℝ))
                    (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)
                have hbase_nonneg : 0 ≤ 1 - (d i : ℝ) / S := by
                  have : (d i : ℝ) / S ≤ 1 := (div_le_one hSpos).mpr hdi_le
                  linarith
                have hexp1 : 1 - (d i : ℝ) / S ≤ Real.exp (-(d i : ℝ) / S) := by
                  rw [neg_div]
                  linarith [Real.add_one_le_exp (-((d i : ℝ) / S))]
                have hpow : (1 - (d i : ℝ) / S) ^ q ≤ Real.exp (-(q : ℝ) * (d i : ℝ) / S) := by
                  calc
                    (1 - (d i : ℝ) / S) ^ q ≤ (Real.exp (-(d i : ℝ) / S)) ^ q :=
                      pow_le_pow_left₀ hbase_nonneg hexp1 q
                    _ = Real.exp ((q : ℝ) * (-(d i : ℝ) / S)) := by rw [← Real.exp_nat_mul]
                    _ = Real.exp (-(q : ℝ) * (d i : ℝ) / S) := by ring_nf
                have hmono : Real.exp (-(q : ℝ) * (d i : ℝ) / S) ≤ Real.exp (-(q : ℝ) * L / S) := by
                  apply Real.exp_le_exp.mpr
                  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
                  have hmul : (q : ℝ) * L ≤ (q : ℝ) * (d i : ℝ) :=
                    mul_le_mul_of_nonneg_left (le_of_lt hLi) hqnn
                  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hSpos)
                exact mul_le_mul_of_nonneg_left (le_trans hind (le_trans hpow hmono))
                  (Nat.cast_nonneg _)
              · rw [zero_mul]
                exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = (∑ i : Fin n, (d i : ℝ)) * Real.exp (-(q : ℝ) * L / S) := by rw [← Finset.sum_mul]
        _ = S * Real.exp (-(q : ℝ) * L / S) := by rw [hSsum]
    linarith
  refine ⟨hpart1, ?_⟩
  intro hmq
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmq)
  have hqm_le : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
  have hratio_ge : (1 : ℝ) ≤ (q : ℝ) / (m : ℝ) := (one_le_div hmpos).mpr hqm_le
  have hratio_pos : (0 : ℝ) < (q : ℝ) / (m : ℝ) := div_pos hqpos hmpos
  have hlog_nn : 0 ≤ Real.log ((q : ℝ) / (m : ℝ)) := Real.log_nonneg hratio_ge
  let L : ℝ := (S / (q : ℝ)) * Real.log ((q : ℝ) / (m : ℝ))
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (le_of_lt hSpos) (le_of_lt hqpos)) hlog_nn
  have hbound := hpart1 L hL
  have hexp_eq : Real.exp (-(q : ℝ) * L / S) = (m : ℝ) / (q : ℝ) := by
    have harg : -(q : ℝ) * L / S = -Real.log ((q : ℝ) / (m : ℝ)) := by
      dsimp only [L]
      field_simp [ne_of_gt hSpos, ne_of_gt hqpos]
    rw [harg, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  rw [hexp_eq] at hbound
  have hrhs :
      (m : ℝ) * L + S * ((m : ℝ) / (q : ℝ)) =
      (S * (m : ℝ) / (q : ℝ)) * (1 + Real.log ((q : ℝ) / (m : ℝ))) := by
    dsimp only [L]
    ring
  linarith
