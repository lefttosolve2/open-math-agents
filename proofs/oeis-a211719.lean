import OMAStatements.S_oeis_a211719
import Mathlib

namespace OMA.P_oeis_a211719

open OMA.S_oeis_a211719

private def sgn (k : ℕ) : ℤ :=
  if k % 2 = 0 then 1 else -1

private lemma sgn_sq (k : ℕ) : sgn k * sgn k = 1 := by
  dsimp only [sgn]; split_ifs <;> decide

private lemma sgn_succ (k : ℕ) : sgn (k + 1) = -sgn k := by
  dsimp only [sgn]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]

private lemma valid_alt_row_diff {n : ℕ} {M : Mat n} (hM : Valid M) (i : Fin n) (j : Fin (n + 1)) :
    sgn (i.succ : ℕ) * (M i.succ j : ℤ) - sgn (i.castSucc : ℕ) * (M i.castSucc j : ℤ) =
      sgn (j : ℕ) * (sgn (i.succ : ℕ) * (M i.succ 0 : ℤ) -
        sgn (i.castSucc : ℕ) * (M i.castSucc 0 : ℤ)) := by
  have hstep : ∀ k : ℕ, (hk : k < n + 1) →
      sgn (i.succ : ℕ) * sgn k * (M i.succ ⟨k, hk⟩ : ℤ) -
        sgn (i.castSucc : ℕ) * sgn k * (M i.castSucc ⟨k, hk⟩ : ℤ) =
      sgn (i.succ : ℕ) * (M i.succ 0 : ℤ) - sgn (i.castSucc : ℕ) * (M i.castSucc 0 : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : sgn 0 = 1 := by decide
      simp [h0]
    | succ k ih =>
      have hk' : k < n := by omega
      have hk1 : k < n + 1 := by omega
      have hb := hM.2 i ⟨k, hk'⟩
      have hs_i : sgn (i.succ : ℕ) = -sgn (i.castSucc : ℕ) := by
        simpa using sgn_succ (i : ℕ)
      have hs_k : sgn (k + 1) = -sgn k := sgn_succ k
      have hblk :
          (sgn (i.succ : ℕ) * sgn (k + 1) * (M i.succ ⟨k + 1, hk⟩ : ℤ) -
            sgn (i.castSucc : ℕ) * sgn (k + 1) * (M i.castSucc ⟨k + 1, hk⟩ : ℤ)) -
          (sgn (i.succ : ℕ) * sgn k * (M i.succ ⟨k, hk1⟩ : ℤ) -
            sgn (i.castSucc : ℕ) * sgn k * (M i.castSucc ⟨k, hk1⟩ : ℤ)) =
          sgn (i.castSucc : ℕ) * sgn k *
            ((M i.castSucc ⟨k, hk1⟩ : ℤ) + M i.succ ⟨k, hk1⟩ +
              M i.castSucc ⟨k + 1, hk⟩ + M i.succ ⟨k + 1, hk⟩) := by
        rw [hs_i, hs_k]
        simp only [Fin.val_castSucc]
        ring
      have hblk' :
          (M i.castSucc ⟨k, hk1⟩ : ℤ) + M i.succ ⟨k, hk1⟩ +
            M i.castSucc ⟨k + 1, hk⟩ + M i.succ ⟨k + 1, hk⟩ = 0 := by
        simpa [Fin.castSucc_mk, Fin.succ_mk] using hb
      rw [hblk', mul_zero] at hblk
      have ih' := ih hk1
      change sgn (i.succ : ℕ) * sgn k * (M i.succ ⟨k, hk1⟩ : ℤ) -
          sgn (i.castSucc : ℕ) * sgn k * (M i.castSucc ⟨k, hk1⟩ : ℤ) = _ at ih'
      linarith
  have hspec := hstep (j : ℕ) j.isLt
  have hj_eq : (⟨(j : ℕ), j.isLt⟩ : Fin (n + 1)) = j := Fin.eta j j.isLt
  rw [hj_eq] at hspec
  have hmul := congrArg (fun z => sgn (j : ℕ) * z) hspec
  have hsq : sgn (j : ℕ) * sgn (j : ℕ) = 1 := sgn_sq (j : ℕ)
  calc sgn (i.succ : ℕ) * (M i.succ j : ℤ) - sgn (i.castSucc : ℕ) * (M i.castSucc j : ℤ)
      = (sgn (j : ℕ) * sgn (j : ℕ)) *
          (sgn (i.succ : ℕ) * (M i.succ j : ℤ) - sgn (i.castSucc : ℕ) * (M i.castSucc j : ℤ)) := by
          rw [hsq, one_mul]
    _ = sgn (j : ℕ) *
          (sgn (i.succ : ℕ) * sgn (j : ℕ) * (M i.succ j : ℤ) -
            sgn (i.castSucc : ℕ) * sgn (j : ℕ) * (M i.castSucc j : ℤ)) := by ring
    _ = sgn (j : ℕ) *
          (sgn (i.succ : ℕ) * (M i.succ 0 : ℤ) - sgn (i.castSucc : ℕ) * (M i.castSucc 0 : ℤ)) := hmul

private lemma valid_alt_eq {n : ℕ} {M : Mat n} (hM : Valid M) (i j : Fin (n + 1)) :
    sgn (i : ℕ) * sgn (j : ℕ) * (M i j : ℤ) =
      sgn (i : ℕ) * (M i 0 : ℤ) + sgn (j : ℕ) * (M j 0 : ℤ) - (M 0 0 : ℤ) := by
  have hcol : ∀ k : ℕ, (hk : k < n + 1) →
      sgn k * sgn (j : ℕ) * (M ⟨k, hk⟩ j : ℤ) - sgn 0 * sgn (j : ℕ) * (M 0 j : ℤ) =
      sgn k * (M ⟨k, hk⟩ 0 : ℤ) - sgn 0 * (M 0 0 : ℤ) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
      simp [h0]
    | succ k ih =>
      have hk' : k < n := by omega
      have hk1 : k < n + 1 := by omega
      have hdiff := valid_alt_row_diff hM ⟨k, hk'⟩ j
      have hm := congrArg (fun z => sgn (j : ℕ) * z) hdiff
      have hsq : sgn (j : ℕ) * sgn (j : ℕ) = 1 := sgn_sq (j : ℕ)
      have hstep :
          sgn (k + 1) * sgn (j : ℕ) * (M ⟨k + 1, hk⟩ j : ℤ) -
            sgn k * sgn (j : ℕ) * (M ⟨k, hk1⟩ j : ℤ) =
          sgn (k + 1) * (M ⟨k + 1, hk⟩ 0 : ℤ) - sgn k * (M ⟨k, hk1⟩ 0 : ℤ) := by
        have hm' : sgn (j : ℕ) * (sgn (k + 1) * (M ⟨k + 1, hk⟩ j : ℤ) -
              sgn k * (M ⟨k, hk1⟩ j : ℤ)) =
            sgn (j : ℕ) * sgn (j : ℕ) * (sgn (k + 1) * (M ⟨k + 1, hk⟩ 0 : ℤ) -
              sgn k * (M ⟨k, hk1⟩ 0 : ℤ)) := by
          simpa [Fin.castSucc_mk, Fin.succ_mk, mul_assoc] using hm
        rw [hsq, one_mul] at hm'
        linarith
      have ih' := ih hk1
      linarith
  have hc := hcol (i : ℕ) i.isLt
  have hi_eq : (⟨(i : ℕ), i.isLt⟩ : Fin (n + 1)) = i := Fin.eta i i.isLt
  rw [hi_eq] at hc
  have hsym : (M 0 j : ℤ) = M j 0 := hM.1 0 j
  have h0 : sgn 0 = 1 := by decide
  rw [hsym, h0, one_mul, one_mul] at hc
  linarith

private lemma valid_two_mul_alt {n : ℕ} {M : Mat n} (hM : Valid M) (i j : Fin (n + 1)) :
    2 * (sgn (i : ℕ) * sgn (j : ℕ) * (M i j : ℤ)) = (M i i : ℤ) + (M j j : ℤ) := by
  have hii := valid_alt_eq hM i i
  have hjj := valid_alt_eq hM j j
  have hij := valid_alt_eq hM i j
  rw [sgn_sq, one_mul] at hii
  rw [sgn_sq, one_mul] at hjj
  linarith

private lemma valid_diag_mod_two {n : ℕ} {M : Mat n} (hM : Valid M) (i : Fin (n + 1)) :
    (M i i : ℤ) % 2 = (M 0 0 : ℤ) % 2 := by
  have h := valid_two_mul_alt hM i 0
  omega

private noncomputable def evenSet := Finset.Icc (-5 : ℤ) 5
private noncomputable def oddSet := Finset.Icc (-6 : ℤ) 5

private lemma mem_entry_of_even {k : ℤ} (hk : k ∈ evenSet) :
    2 * k ∈ Finset.Icc (-11 : ℤ) 11 := by
  simp only [evenSet, Finset.mem_Icc] at hk ⊢; omega

private lemma mem_entry_of_odd {k : ℤ} (hk : k ∈ oddSet) :
    2 * k + 1 ∈ Finset.Icc (-11 : ℤ) 11 := by
  simp only [oddSet, Finset.mem_Icc] at hk ⊢; omega

private lemma mem_entry_avg {a b : ℤ}
    (ha : a ∈ Finset.Icc (-11 : ℤ) 11) (hb : b ∈ Finset.Icc (-11 : ℤ) 11)
    (hs : ℤ) (hsq : hs * hs = 1) (hpar : a % 2 = b % 2) :
    hs * ((a + b) / 2) ∈ Finset.Icc (-11 : ℤ) 11 := by
  simp only [Finset.mem_Icc] at ha hb ⊢
  have hs_cases : hs = 1 ∨ hs = -1 := by
    have : (hs - 1) * (hs + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> linarith
  rcases hs_cases with rfl | rfl <;> omega

private noncomputable def buildMat {n : ℕ} (d : Fin (n + 1) → Entry)
    (hpar : ∀ i, (d i : ℤ) % 2 = (d 0 : ℤ) % 2) : Good n :=
  ⟨fun i j => ⟨sgn (i : ℕ) * sgn (j : ℕ) * (((d i : ℤ) + (d j : ℤ)) / 2), by
    have hsq : (sgn (i : ℕ) * sgn (j : ℕ)) * (sgn (i : ℕ) * sgn (j : ℕ)) = 1 := by
      calc (sgn (i : ℕ) * sgn (j : ℕ)) * (sgn (i : ℕ) * sgn (j : ℕ))
          = (sgn (i : ℕ) * sgn (i : ℕ)) * (sgn (j : ℕ) * sgn (j : ℕ)) := by ring
        _ = 1 * 1 := by rw [sgn_sq, sgn_sq]
        _ = 1 := rfl
    have hij : (d i : ℤ) % 2 = (d j : ℤ) % 2 := by rw [hpar i, hpar j]
    exact mem_entry_avg (Finset.mem_Icc.mpr (Finset.mem_Icc.mp (d i).2))
      (Finset.mem_Icc.mpr (Finset.mem_Icc.mp (d j).2)) _ hsq hij⟩, by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simp only [mul_comm (sgn (i : ℕ)), add_comm (d i : ℤ)]
    · have hi0 := hpar i.castSucc
      have hi1 := hpar i.succ
      have hj0 := hpar j.castSucc
      have hj1 := hpar j.succ
      have hd00 : 2 * (((d i.castSucc : ℤ) + (d j.castSucc : ℤ)) / 2) =
          (d i.castSucc : ℤ) + (d j.castSucc : ℤ) := by omega
      have hd10 : 2 * (((d i.succ : ℤ) + (d j.castSucc : ℤ)) / 2) =
          (d i.succ : ℤ) + (d j.castSucc : ℤ) := by omega
      have hd01 : 2 * (((d i.castSucc : ℤ) + (d j.succ : ℤ)) / 2) =
          (d i.castSucc : ℤ) + (d j.succ : ℤ) := by omega
      have hd11 : 2 * (((d i.succ : ℤ) + (d j.succ : ℤ)) / 2) =
          (d i.succ : ℤ) + (d j.succ : ℤ) := by omega
      have hsi := sgn_succ (i : ℕ)
      have hsj := sgn_succ (j : ℕ)
      apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
      rw [mul_zero]
      simp only [Fin.val_castSucc, Fin.val_succ, mul_add]
      rw [show (2 : ℤ) * (sgn (i : ℕ) * sgn (j : ℕ) * (((d i.castSucc : ℤ) + d j.castSucc) / 2)) =
          sgn (i : ℕ) * sgn (j : ℕ) * (2 * (((d i.castSucc : ℤ) + d j.castSucc) / 2)) by ring, hd00]
      rw [show (2 : ℤ) * (sgn (i + 1 : ℕ) * sgn (j : ℕ) * (((d i.succ : ℤ) + d j.castSucc) / 2)) =
          sgn (i + 1 : ℕ) * sgn (j : ℕ) * (2 * (((d i.succ : ℤ) + d j.castSucc) / 2)) by ring, hd10]
      rw [show (2 : ℤ) * (sgn (i : ℕ) * sgn (j + 1 : ℕ) * (((d i.castSucc : ℤ) + d j.succ) / 2)) =
          sgn (i : ℕ) * sgn (j + 1 : ℕ) * (2 * (((d i.castSucc : ℤ) + d j.succ) / 2)) by ring, hd01]
      rw [show (2 : ℤ) * (sgn (i + 1 : ℕ) * sgn (j + 1 : ℕ) * (((d i.succ : ℤ) + d j.succ) / 2)) =
          sgn (i + 1 : ℕ) * sgn (j + 1 : ℕ) * (2 * (((d i.succ : ℤ) + d j.succ) / 2)) by ring, hd11]
      rw [hsi, hsj]
      ring⟩

private noncomputable def goodEquiv (n : ℕ) :
    Good n ≃ (Fin (n + 1) → ↥evenSet) ⊕ (Fin (n + 1) → ↥oddSet) where
  toFun M :=
    if he : (M.1 0 0 : ℤ) % 2 = 0 then
      Sum.inl fun i => ⟨(M.1 i i : ℤ) / 2, by
        have hpar : (M.1 i i : ℤ) % 2 = 0 := by rw [valid_diag_mod_two M.2 i, he]
        have hmem := Finset.mem_Icc.mp (M.1 i i).2
        simp only [evenSet, Finset.mem_Icc]; omega⟩
    else
      Sum.inr fun i => ⟨((M.1 i i : ℤ) - 1) / 2, by
        have hpar : (M.1 i i : ℤ) % 2 = 1 := by rw [valid_diag_mod_two M.2 i]; omega
        have hmem := Finset.mem_Icc.mp (M.1 i i).2
        simp only [oddSet, Finset.mem_Icc]; omega⟩
  invFun s := match s with
    | Sum.inl f =>
      buildMat (fun i => ⟨2 * (f i : ℤ), mem_entry_of_even (f i).2⟩) fun i => by simp
    | Sum.inr f =>
      buildMat (fun i => ⟨2 * (f i : ℤ) + 1, mem_entry_of_odd (f i).2⟩) fun i => by simp
  left_inv M := by
    ext i j
    have hpar := valid_diag_mod_two M.2
    have halt := valid_two_mul_alt M.2 i j
    have hsq : sgn (i : ℕ) * sgn (j : ℕ) * (sgn (i : ℕ) * sgn (j : ℕ)) = 1 := by
      calc sgn (i : ℕ) * sgn (j : ℕ) * (sgn (i : ℕ) * sgn (j : ℕ))
          = (sgn (i : ℕ) * sgn (i : ℕ)) * (sgn (j : ℕ) * sgn (j : ℕ)) := by ring
        _ = 1 := by rw [sgn_sq, sgn_sq, mul_one]
    by_cases he : (M.1 0 0 : ℤ) % 2 = 0
    · simp only [he, ↓reduceDIte, buildMat]
      have hi : (M.1 i i : ℤ) % 2 = 0 := by rw [hpar i, he]
      have hj : (M.1 j j : ℤ) % 2 = 0 := by rw [hpar j, he]
      have hdiv : (2 * ((M.1 i i : ℤ) / 2) + 2 * ((M.1 j j : ℤ) / 2)) / 2 =
          sgn (i : ℕ) * sgn (j : ℕ) * (M.1 i j : ℤ) := by omega
      rw [hdiv, ← mul_assoc, hsq, one_mul]
    · simp only [he, ↓reduceDIte, buildMat]
      have hi : (M.1 i i : ℤ) % 2 = 1 := by rw [hpar i]; omega
      have hj : (M.1 j j : ℤ) % 2 = 1 := by rw [hpar j]; omega
      have hdiv : (2 * (((M.1 i i : ℤ) - 1) / 2) + 1 +
            (2 * (((M.1 j j : ℤ) - 1) / 2) + 1)) / 2 =
          sgn (i : ℕ) * sgn (j : ℕ) * (M.1 i j : ℤ) := by omega
      rw [hdiv, ← mul_assoc, hsq, one_mul]
  right_inv s := by
    cases s with
    | inl f =>
      have h0 : (buildMat (fun i => ⟨2 * (f i : ℤ), mem_entry_of_even (f i).2⟩)
          (fun _ => by simp) |>.1 0 0 : ℤ) % 2 = 0 := by
        simp [buildMat, sgn]; omega
      simp only [h0, ↓reduceDIte]
      congr 1; funext i; ext
      simp only [buildMat]
      have hsq : sgn (i : ℕ) * sgn (i : ℕ) = 1 := sgn_sq (i : ℕ)
      have heq : sgn (i : ℕ) * sgn (i : ℕ) * ((2 * (f i : ℤ) + 2 * (f i : ℤ)) / 2) =
          2 * (f i : ℤ) := by
        rw [hsq, one_mul]; omega
      rw [heq]; omega
    | inr f =>
      have h0 : (buildMat (fun i => ⟨2 * (f i : ℤ) + 1, mem_entry_of_odd (f i).2⟩)
          (fun _ => by simp) |>.1 0 0 : ℤ) % 2 ≠ 0 := by
        simp [buildMat, sgn]; omega
      simp only [h0, ↓reduceDIte]
      congr 1; funext i; ext
      simp only [buildMat]
      have hsq : sgn (i : ℕ) * sgn (i : ℕ) = 1 := sgn_sq (i : ℕ)
      have heq : sgn (i : ℕ) * sgn (i : ℕ) *
            ((2 * (f i : ℤ) + 1 + (2 * (f i : ℤ) + 1)) / 2) =
          2 * (f i : ℤ) + 1 := by
        rw [hsq, one_mul]; omega
      rw [heq]; omega

private lemma card_evenSet : Fintype.card ↥evenSet = 11 := by
  rw [Fintype.card_coe]; decide

private lemma card_oddSet : Fintype.card ↥oddSet = 12 := by
  rw [Fintype.card_coe]; decide

end OMA.P_oeis_a211719

theorem OMA.solution : type_of% @OMA.S_oeis_a211719.main := by
  intro n _
  rw [Fintype.card_congr (OMA.P_oeis_a211719.goodEquiv n),
    Fintype.card_sum, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, OMA.P_oeis_a211719.card_evenSet, OMA.P_oeis_a211719.card_oddSet,
    add_comm 1 n]
