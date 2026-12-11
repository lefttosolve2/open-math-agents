import OMAStatements.S_mo_233428

namespace OMA.P_mo_233428

open OMA.S_mo_233428
open scoped BigOperators

/-! ### Section 1: Elementary helpers and properties of `symOrder`, `validSplit`, `chRecurrenceRHS` -/

private lemma symOrder_pos (d l : ℕ) (ds rs : Fin l → ℕ) : 0 < symOrder d l ds rs := by
  unfold symOrder
  exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

private lemma one_div_symOrder_le_one (d l : ℕ) (ds rs : Fin l → ℕ) :
    (1 : ℝ) / (symOrder d l ds rs : ℝ) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (symOrder d l ds rs : ℝ) := by
    exact_mod_cast symOrder_pos d l ds rs
  exact div_le_one_of_le₀ h1 (by linarith)

private lemma nat_le_two_pow (d : ℕ) : (d : ℝ) ≤ (2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith

private lemma pow_four_le_sixteen_pow (d : ℕ) : (d : ℝ) ^ 4 ≤ (16 : ℝ) ^ d := by
  have h : (d : ℝ) ≤ (2 : ℝ) ^ d := nat_le_two_pow d
  have h4 : (d : ℝ) ^ 4 ≤ ((2 : ℝ) ^ d) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg d) h 4
  calc (d : ℝ) ^ 4 ≤ ((2 : ℝ) ^ d) ^ 4 := h4
    _ = ((2 : ℝ) ^ 4) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (16 : ℝ) ^ d := by norm_num

private lemma validSplit_ds_lt {d r l : ℕ} {p : (Fin l → ℕ) × (Fin l → ℕ)}
    (hp : p ∈ validSplit d r l) (hd : 1 ≤ d) (i : Fin l) : p.1 i < d := by
  unfold validSplit at hp
  rw [Finset.mem_filter] at hp
  have hsum : ∑ j : Fin l, p.1 j = d - 2 := hp.2.2.1
  have hle : p.1 i ≤ ∑ j : Fin l, p.1 j :=
    Finset.single_le_sum (f := p.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma chRecurrenceRHS_nonneg {N : ℕ → ℕ → ℝ} (hN : ∀ d r, 0 ≤ N d r) (d r : ℕ) :
    0 ≤ chRecurrenceRHS N d r := by
  unfold chRecurrenceRHS
  apply add_nonneg
  · exact mul_nonneg (by positivity) (hN d (r - 1))
  · apply Finset.sum_nonneg
    intro l _
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg
    · apply mul_nonneg
      · positivity
      · positivity
    · apply Finset.prod_nonneg
      intro i _
      exact div_nonneg (mul_nonneg (by positivity) (hN (p.1 i) (p.2 i))) (by positivity)

private lemma chRecurrenceRHS_congr {N1 N2 : ℕ → ℕ → ℝ} {d r : ℕ} (hd : 1 ≤ d)
    (hprev : N1 d (r - 1) = N2 d (r - 1))
    (hlt : ∀ d' r', d' < d → N1 d' r' = N2 d' r') :
    chRecurrenceRHS N1 d r = chRecurrenceRHS N2 d r := by
  unfold chRecurrenceRHS
  rw [hprev]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hlt (p.1 i) (p.2 i) (validSplit_ds_lt hp hd i)]

/-! ### Section 2: Part 1 — Existence and uniqueness of the recurrence solution -/

private noncomputable def chSolRow (b : ℕ → ℝ) (Nprev : ℕ → ℕ → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => if d = 0 then 0 else b d
  | r + 1 =>
      if r + 1 ≤ d then
        (2 * (d - (r + 1) + 1 : ℕ) : ℝ) * chSolRow b Nprev d r +
        ∑ l ∈ Finset.Icc 1 (min (r + 1) (d - (r + 1) - 2)),
          ∑ p ∈ validSplit d (r + 1) l,
            (1 / (symOrder d l p.1 p.2 : ℝ)) *
            (((d + (r + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
            ∏ i : Fin l,
              ((2 * (p.2 i : ℝ)) * Nprev (p.1 i) (p.2 i) /
                ((p.1 i + p.2 i - 1).factorial : ℝ))
      else 0

private noncomputable def chSolUpto (b : ℕ → ℝ) : ℕ → (ℕ → ℕ → ℝ)
  | 0 => fun _ _ => 0
  | D + 1 =>
      let Nprev := chSolUpto b D
      fun d r => if d = D + 1 then chSolRow b Nprev (D + 1) r else Nprev d r

private noncomputable def chSol (b : ℕ → ℝ) (d r : ℕ) : ℝ :=
  chSolUpto b d d r

private lemma chSolUpto_eq_of_le (b : ℕ → ℝ) {D d : ℕ} (hd : d ≤ D) (r : ℕ) :
    chSolUpto b D d r = chSol b d r := by
  induction D with
  | zero =>
      have : d = 0 := by omega
      subst this; rfl
  | succ D ih =>
      by_cases heq : d = D + 1
      · subst heq; rfl
      · dsimp only [chSolUpto]
        rw [if_neg heq]
        exact ih (by omega)

private lemma chSolUpto_zero_of_gt (b : ℕ → ℝ) {D d : ℕ} (hd : D < d) (r : ℕ) :
    chSolUpto b D d r = 0 := by
  induction D with
  | zero => rfl
  | succ D ih =>
      dsimp only [chSolUpto]
      rw [if_neg (by omega)]
      exact ih (by omega)

private lemma chSolRow_nonneg {b : ℕ → ℝ} (hb : ∀ d, 0 ≤ b d)
    {Nprev : ℕ → ℕ → ℝ} (hN : ∀ d r, 0 ≤ Nprev d r) (d r : ℕ) :
    0 ≤ chSolRow b Nprev d r := by
  induction r with
  | zero =>
      dsimp only [chSolRow]
      split_ifs
      · exact le_refl 0
      · exact hb d
  | succ r ih =>
      dsimp only [chSolRow]
      split_ifs
      · apply add_nonneg
        · exact mul_nonneg (by positivity) ih
        · apply Finset.sum_nonneg
          intro l _
          apply Finset.sum_nonneg
          intro p _
          apply mul_nonneg
          · apply mul_nonneg <;> positivity
          · apply Finset.prod_nonneg
            intro i _
            exact div_nonneg (mul_nonneg (by positivity) (hN (p.1 i) (p.2 i))) (by positivity)
      · exact le_refl 0

private lemma chSolUpto_nonneg {b : ℕ → ℝ} (hb : ∀ d, 0 ≤ b d) (D d r : ℕ) :
    0 ≤ chSolUpto b D d r := by
  induction D generalizing d r with
  | zero => exact le_refl 0
  | succ D ih =>
      dsimp only [chSolUpto]
      split_ifs
      · exact chSolRow_nonneg hb (fun d' r' => ih d' r') (D + 1) r
      · exact ih d r

private lemma chSol_exists_unique (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d) :
    ∃! N : ℕ → ℕ → ℝ,
      SatisfiesCHRecurrence N ∧
      (∀ d, 1 ≤ d → N d 0 = b d) ∧
      (∀ d r, d = 0 ∨ d < r → N d r = 0) := by
  refine ⟨chSol b, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro d r
    exact chSolUpto_nonneg hb d d r
  · intro d r hd hr hrd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have h1 : chSol b (d' + 1) (r' + 1) =
        chSolRow b (chSolUpto b d') (d' + 1) (r' + 1) := by
      unfold chSol
      dsimp only [chSolUpto]
      rw [if_pos rfl]
    have h2 : chSol b (d' + 1) r' =
        chSolRow b (chSolUpto b d') (d' + 1) r' := by
      unfold chSol
      dsimp only [chSolUpto]
      rw [if_pos rfl]
    rw [h1]
    dsimp only [chSolRow]
    rw [if_pos hrd, ← h2]
    unfold chRecurrenceRHS
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hlt : p.1 i < d' + 1 := validSplit_ds_lt hp (by omega) i
    rw [chSolUpto_eq_of_le b (by omega : p.1 i ≤ d') (p.2 i)]
  · intro d hd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    unfold chSol
    dsimp only [chSolUpto, chSolRow]
    simp
  · intro d r hcond
    rcases hcond with rfl | hlt
    · rfl
    · cases d with
      | zero => rfl
      | succ d' =>
          cases r with
          | zero => omega
          | succ r' =>
              unfold chSol
              dsimp only [chSolUpto, chSolRow]
              rw [if_pos rfl, if_neg (by omega)]
  · intro N ⟨hrec, hbN, hzero⟩
    have hmain : ∀ d r, N d r = chSol b d r := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
          intro r
          by_cases hd0 : d = 0
          · subst hd0
            rw [hzero 0 r (Or.inl rfl)]
            rfl
          · induction r with
            | zero =>
                rw [hbN d (by omega)]
                obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
                unfold chSol
                dsimp only [chSolUpto, chSolRow]
                simp
            | succ r ihr =>
                by_cases hrd : r + 1 ≤ d
                · rw [hrec.2 d (r + 1) (by omega) (by omega) hrd]
                  have hsol_rec : chSol b d (r + 1) = chRecurrenceRHS (chSol b) d (r + 1) := by
                    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
                    have h1 : chSol b (d' + 1) (r + 1) =
                        chSolRow b (chSolUpto b d') (d' + 1) (r + 1) := by
                      unfold chSol; dsimp only [chSolUpto]; rw [if_pos rfl]
                    have h2 : chSol b (d' + 1) r =
                        chSolRow b (chSolUpto b d') (d' + 1) r := by
                      unfold chSol; dsimp only [chSolUpto]; rw [if_pos rfl]
                    rw [h1]
                    dsimp only [chSolRow]
                    rw [if_pos hrd, ← h2]
                    unfold chRecurrenceRHS
                    congr 1
                    apply Finset.sum_congr rfl
                    intro l _
                    apply Finset.sum_congr rfl
                    intro p hp
                    congr 1
                    apply Finset.prod_congr rfl
                    intro i _
                    have hlt' : p.1 i < d' + 1 := validSplit_ds_lt hp (by omega) i
                    rw [chSolUpto_eq_of_le b (by omega : p.1 i ≤ d') (p.2 i)]
                  rw [hsol_rec]
                  exact chRecurrenceRHS_congr (by omega) (by simpa using ihr)
                    (fun d' r' hlt' => ih d' hlt' r')
                · rw [hzero d (r + 1) (Or.inr (by omega))]
                  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
                  unfold chSol
                  dsimp only [chSolUpto, chSolRow]
                  rw [if_pos rfl, if_neg hrd]
    funext d r
    exact hmain d r

/-! ### Section 3: Quadratic-inverse convolution bound -/

private lemma sum_inv_sq_le_two_sub (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          simp
          norm_num
      | succ m' =>
          have hmem : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
          have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert hmem]
          have hih := ih (by omega)
          have ha : (0 : ℝ) < (m' + 1 : ℕ) := by positivity
          have hb : (0 : ℝ) < (m' + 2 : ℕ) := by positivity
          have hstep : (1 : ℝ) / ((m' + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((m' + 1 : ℕ) : ℝ) - 1 / ((m' + 2 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ (ne_of_gt ha) (ne_of_gt hb)]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            nlinarith
          linarith

private lemma sum_inv_sq_le_two (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  cases m with
  | zero => simp
  | succ m' =>
      have h := sum_inv_sq_le_two_sub (m' + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((m' + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma inv_sq_conv_two (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1),
        (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) ≤
      8 / ((n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpt : ∀ k ∈ Finset.Icc 1 (n - 1),
      (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) ≤
        (2 / ((n : ℝ) ^ 2)) * ((1 : ℝ) / ((k : ℝ) ^ 2) + 1 / (((n - k : ℕ) : ℝ) ^ 2)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have ha : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hb : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      have : 0 < n - k := by omega
      positivity
    have hab : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
    have hsq : (n : ℝ) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 + ((n - k : ℕ) : ℝ) ^ 2) := by
      rw [← hab]
      nlinarith [sq_nonneg ((k : ℝ) - ((n - k : ℕ) : ℝ))]
    have hdiv : (1 : ℝ) / ((k : ℝ) ^ 2) + 1 / (((n - k : ℕ) : ℝ) ^ 2) =
        (((n - k : ℕ) : ℝ) ^ 2 + (k : ℝ) ^ 2) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) := by
      rw [div_add_div _ _ (ne_of_gt (pow_pos ha 2)) (ne_of_gt (pow_pos hb 2))]
      ring
    rw [hdiv]
    rw [← mul_div_mul_comm]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (pow_pos ha 2) (pow_pos hb 2)]
  have hsum1 : ∑ k ∈ Finset.Icc 1 (n - 1),
      (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) ≤
      (2 / ((n : ℝ) ^ 2)) *
        ((∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((k : ℝ) ^ 2)) +
         (∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (((n - k : ℕ) : ℝ) ^ 2))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  have hrev : ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (((n - k : ℕ) : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
    apply Finset.sum_nbij (fun k => n - k)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨n - k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro _ _; rfl
  rw [hrev] at hsum1
  have hle2 := sum_inv_sq_le_two (n - 1)
  calc ∑ k ∈ Finset.Icc 1 (n - 1),
          (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2))
      ≤ (2 / ((n : ℝ) ^ 2)) * (2 + 2) := by
        refine le_trans hsum1 ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 / ((n : ℝ) ^ 2) := by ring

private def posComps (l n : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset (fun _ : Fin l => Finset.range (n + 1))).filter
    (fun ds => (∀ i : Fin l, 1 ≤ ds i) ∧ ∑ i : Fin l, ds i = n)

private lemma inv_sq_conv (l : ℕ) : ∀ n : ℕ, 1 ≤ l → l ≤ n →
    ∑ ds ∈ posComps l n, ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 2) ≤
      (8 : ℝ) ^ (l - 1) / ((n : ℝ) ^ 2) := by
  induction l with
  | zero => intro _ hl; omega
  | succ l ih =>
      intro n _ hln
      cases l with
      | zero =>
          have hsingle : posComps 1 n = {fun _ : Fin 1 => n} := by
            ext ds
            simp only [posComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
              Finset.mem_singleton, Fin.sum_univ_one]
            constructor
            · rintro ⟨_, _, hsum⟩
              funext i
              fin_cases i
              exact hsum
            · rintro rfl
              exact ⟨fun _ => by dsimp only; omega, fun _ => by dsimp only; omega, rfl⟩
          rw [hsingle, Finset.sum_singleton, Fin.prod_univ_one]
          simp
      | succ l' =>
          have hl1 : 1 ≤ l' + 1 := by omega
          have hpart : ∑ ds ∈ posComps (l' + 2) n,
              ∏ i : Fin (l' + 2), (1 : ℝ) / ((ds i : ℝ) ^ 2) =
              ∑ k ∈ Finset.Icc 1 (n - (l' + 1)),
                ∑ ds ∈ (posComps (l' + 2) n).filter (fun ds => ds (Fin.last (l' + 1)) = k),
                  ∏ i : Fin (l' + 2), (1 : ℝ) / ((ds i : ℝ) ^ 2) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun ds : Fin (l' + 2) → ℕ =>
                ds (Fin.last (l' + 1)))]
            intro ds hds
            simp only [posComps, Finset.mem_filter] at hds
            rw [Finset.mem_Icc]
            have h1 : 1 ≤ ds (Fin.last (l' + 1)) := hds.2.1 _
            have hsum_init : l' + 1 ≤ ∑ i : Fin (l' + 1), ds (Fin.castSucc i) := by
              calc l' + 1 = ∑ _i : Fin (l' + 1), 1 := by simp
                _ ≤ ∑ i : Fin (l' + 1), ds (Fin.castSucc i) :=
                    Finset.sum_le_sum (fun i _ => hds.2.1 (Fin.castSucc i))
            have hsum_tot := hds.2.2
            rw [Fin.sum_univ_castSucc] at hsum_tot
            omega
          rw [hpart]
          have hfiber : ∀ k ∈ Finset.Icc 1 (n - (l' + 1)),
              ∑ ds ∈ (posComps (l' + 2) n).filter (fun ds => ds (Fin.last (l' + 1)) = k),
                ∏ i : Fin (l' + 2), (1 : ℝ) / ((ds i : ℝ) ^ 2) =
              ((1 : ℝ) / ((k : ℝ) ^ 2)) *
                ∑ ds' ∈ posComps (l' + 1) (n - k),
                  ∏ i : Fin (l' + 1), (1 : ℝ) / ((ds' i : ℝ) ^ 2) := by
            intro k hk
            rw [Finset.mem_Icc] at hk
            rw [Finset.mul_sum]
            apply Finset.sum_nbij (fun ds => fun i : Fin (l' + 1) => ds (Fin.castSucc i))
            · intro ds hds
              simp only [Finset.mem_filter, posComps, Fintype.mem_piFinset,
                Finset.mem_range] at hds ⊢
              have hsum_tot := hds.1.2.2
              rw [Fin.sum_univ_castSucc, hds.2] at hsum_tot
              refine ⟨?_, fun i => hds.1.2.1 (Fin.castSucc i), by omega⟩
              intro i
              have hle : ds (Fin.castSucc i) ≤ ∑ j : Fin (l' + 1), ds (Fin.castSucc j) :=
                Finset.single_le_sum (f := fun j => ds (Fin.castSucc j))
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            · intro ds1 hds1 ds2 hds2 heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hds1 hds2
              funext i
              refine Fin.lastCases ?_ ?_ i
              · exact hds1.2.trans hds2.2.symm
              · intro j
                exact congrFun heq j
            · intro ds' hds'
              simp only [Finset.mem_coe, posComps, Finset.mem_filter, Fintype.mem_piFinset,
                Finset.mem_range] at hds'
              refine ⟨Fin.snoc ds' k, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_filter, posComps, Fintype.mem_piFinset,
                  Finset.mem_range]
                refine ⟨⟨?_, ?_, ?_⟩, Fin.snoc_last (α := fun _ => ℕ) k ds'⟩
                · intro i
                  refine Fin.lastCases ?_ ?_ i
                  · rw [Fin.snoc_last]; omega
                  · intro j; rw [Fin.snoc_castSucc]; have := hds'.1 j; omega
                · intro i
                  refine Fin.lastCases ?_ ?_ i
                  · rw [Fin.snoc_last]; omega
                  · intro j; rw [Fin.snoc_castSucc]; exact hds'.2.1 j
                · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
                  have hcongr : ∑ i : Fin (l' + 1), Fin.snoc (α := fun _ => ℕ) ds' k (Fin.castSucc i) =
                      ∑ i : Fin (l' + 1), ds' i := by
                    apply Finset.sum_congr rfl
                    intro i _; exact Fin.snoc_castSucc (α := fun _ => ℕ) k ds' i
                  rw [hcongr, hds'.2.2]
                  omega
              · funext j
                exact Fin.snoc_castSucc (α := fun _ => ℕ) k ds' j
            · intro ds hds
              simp only [Finset.mem_filter] at hds
              rw [Fin.prod_univ_castSucc, hds.2, mul_comm]
          rw [Finset.sum_congr rfl hfiber]
          have hbound : ∑ k ∈ Finset.Icc 1 (n - (l' + 1)),
              ((1 : ℝ) / ((k : ℝ) ^ 2)) *
                ∑ ds' ∈ posComps (l' + 1) (n - k),
                  ∏ i : Fin (l' + 1), (1 : ℝ) / ((ds' i : ℝ) ^ 2) ≤
              (8 : ℝ) ^ l' *
                ∑ k ∈ Finset.Icc 1 (n - 1),
                  (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) := by
            have hsub : Finset.Icc 1 (n - (l' + 1)) ⊆ Finset.Icc 1 (n - 1) := by
              intro k hk
              rw [Finset.mem_Icc] at hk ⊢
              omega
            calc ∑ k ∈ Finset.Icc 1 (n - (l' + 1)),
                    ((1 : ℝ) / ((k : ℝ) ^ 2)) *
                      ∑ ds' ∈ posComps (l' + 1) (n - k),
                        ∏ i : Fin (l' + 1), (1 : ℝ) / ((ds' i : ℝ) ^ 2)
                ≤ ∑ k ∈ Finset.Icc 1 (n - (l' + 1)),
                    (8 : ℝ) ^ l' *
                      ((1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2))) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  rw [Finset.mem_Icc] at hk
                  have hih := ih (n - k) hl1 (by omega)
                  have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)
                  calc ((1 : ℝ) / ((k : ℝ) ^ 2)) *
                          ∑ ds' ∈ posComps (l' + 1) (n - k),
                            ∏ i : Fin (l' + 1), (1 : ℝ) / ((ds' i : ℝ) ^ 2)
                      ≤ ((1 : ℝ) / ((k : ℝ) ^ 2)) * ((8 : ℝ) ^ l' / (((n - k : ℕ) : ℝ) ^ 2)) := by
                        simpa using hmul
                    _ = (8 : ℝ) ^ l' * ((1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2))) := by
                        ring
              _ = (8 : ℝ) ^ l' *
                    ∑ k ∈ Finset.Icc 1 (n - (l' + 1)),
                      (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) := by
                  rw [← Finset.mul_sum]
              _ ≤ (8 : ℝ) ^ l' *
                    ∑ k ∈ Finset.Icc 1 (n - 1),
                      (1 : ℝ) / (((k : ℝ) ^ 2) * (((n - k : ℕ) : ℝ) ^ 2)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          have hconv := inv_sq_conv_two n (by omega)
          calc ∑ k ∈ Finset.Icc 1 (n - (l' + 1)),
                  ((1 : ℝ) / ((k : ℝ) ^ 2)) *
                    ∑ ds' ∈ posComps (l' + 1) (n - k),
                      ∏ i : Fin (l' + 1), (1 : ℝ) / ((ds' i : ℝ) ^ 2)
              ≤ (8 : ℝ) ^ l' * (8 / ((n : ℝ) ^ 2)) :=
                le_trans hbound (mul_le_mul_of_nonneg_left hconv (by positivity))
            _ = (8 : ℝ) ^ (l' + 1) / ((n : ℝ) ^ 2) := by
                rw [pow_succ]; ring

/-! ### Section 4: Counting valid `rs` and main inductive exponential-factorial bound -/

private lemma card_rs_mul_le {d r l : ℕ} (hl : 1 ≤ l)
    (ds : Fin l → ℕ) (hds_sum : ∑ i : Fin l, ds i = d - 2) :
    ((Fintype.piFinset (fun _ : Fin l => Finset.range (d + 1))).filter
      (fun rs => (∀ i : Fin l, 2 ≤ rs i ∧ rs i ≤ ds i) ∧ ∑ i : Fin l, rs i = r + l)).card *
        (d - 2) ≤
      l * ∏ i : Fin l, ds i := by
  have : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin l)) ds
    Finset.univ_nonempty
  have hmax : d - 2 ≤ l * ds i0 := by
    calc d - 2 = ∑ i : Fin l, ds i := hds_sum.symm
      _ ≤ ∑ _i : Fin l, ds i0 := Finset.sum_le_sum (fun i _ => hi0_max i (Finset.mem_univ i))
      _ = l * ds i0 := by simp
  let S := (Fintype.piFinset (fun _ : Fin l => Finset.range (d + 1))).filter
    (fun rs => (∀ i : Fin l, 2 ≤ rs i ∧ rs i ≤ ds i) ∧ ∑ i : Fin l, rs i = r + l)
  let T := Fintype.piFinset (fun i : { i : Fin l // i ≠ i0 } => Finset.Icc 1 (ds i.1))
  have hcard_le : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun rs (i : { i : Fin l // i ≠ i0 }) => rs i.1)
    · intro rs hrs
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hrs
      simp only [Finset.mem_coe, T, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hi := hrs.2.1 i.1
      omega
    · intro rs1 hrs1 rs2 hrs2 heq
      simp only [Finset.mem_coe, S, Finset.mem_filter] at hrs1 hrs2
      have hne_eq : ∀ i : Fin l, i ≠ i0 → rs1 i = rs2 i := fun i hi =>
        congrFun heq ⟨i, hi⟩
      funext i
      by_cases hi : i = i0
      · subst hi
        have hs1 := hrs1.2.2
        have hs2 := hrs2.2.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs1 hs2
        have hrest : ∑ j ∈ Finset.univ.erase i, rs1 j = ∑ j ∈ Finset.univ.erase i, rs2 j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hne_eq j (Finset.mem_erase.mp hj).1
        omega
      · exact hne_eq i hi
  have hT_card : T.card * ds i0 = ∏ i : Fin l, ds i := by
    rw [Fintype.card_piFinset]
    have hcard_icc : ∀ i : { i : Fin l // i ≠ i0 }, (Finset.Icc 1 (ds i.1)).card = ds i.1 := by
      intro i
      rw [Nat.card_Icc]
      omega
    simp only [hcard_icc]
    have hprod_sub : (∏ i : { i : Fin l // i ≠ i0 }, ds i.1) =
        ∏ i ∈ Finset.univ.erase i0, ds i := by
      rw [← Finset.prod_subtype (Finset.univ.erase i0) (fun i => by simp)]
    rw [hprod_sub, mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  calc S.card * (d - 2)
      ≤ S.card * (l * ds i0) := Nat.mul_le_mul_left _ hmax
    _ = l * (S.card * ds i0) := by ring
    _ ≤ l * (T.card * ds i0) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard_le)
    _ = l * ∏ i : Fin l, ds i := by rw [hT_card]

private lemma normalized_bound {N : ℕ → ℕ → ℝ} (hrec : SatisfiesCHRecurrence N)
    {M0 B0 : ℝ} (hM0 : 0 < M0) (hB0 : 0 < B0)
    (hb : ∀ d, 1 ≤ d → N d 0 ≤ M0 * B0 ^ d * ((d - 1).factorial : ℝ)) :
    let M : ℝ := max M0 1
    let B : ℝ := max (16 * B0) (2 * Real.exp (64 * M))
    ∀ d r, 1 ≤ d → r ≤ d →
      N d r / ((d + r - 1).factorial : ℝ) ≤ M * B ^ d * 4 ^ r / ((d : ℝ) ^ 4) := by
  intro M B
  have hM1 : (1 : ℝ) ≤ M := le_max_right M0 1
  have hM0_le : M0 ≤ M := le_max_left M0 1
  have hM_pos : (0 : ℝ) < M := by linarith
  have hB_ge1 : 16 * B0 ≤ B := le_max_left _ _
  have hB_ge2 : 2 * Real.exp (64 * M) ≤ B := le_max_right _ _
  have hB_pos : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB_ge2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro r hd hrd
      induction r with
      | zero =>
          have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by positivity
          have hN0 := hb d hd
          have hdiv : N d 0 / ((d + 0 - 1).factorial : ℝ) ≤ M0 * B0 ^ d := by
            simp only [add_zero]
            rw [div_le_iff₀ hfac_pos]
            exact hN0
          have hd4 : (d : ℝ) ^ 4 ≤ (16 : ℝ) ^ d := pow_four_le_sixteen_pow d
          calc N d 0 / ((d + 0 - 1).factorial : ℝ)
              ≤ M0 * B0 ^ d := hdiv
            _ ≤ M * B0 ^ d := mul_le_mul_of_nonneg_right hM0_le (by positivity)
            _ = M * B0 ^ d * (d : ℝ) ^ 4 / (d : ℝ) ^ 4 := by
                field_simp
            _ ≤ M * B0 ^ d * (16 : ℝ) ^ d / (d : ℝ) ^ 4 := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hd4 (by positivity)
            _ = M * (16 * B0) ^ d * 4 ^ 0 / (d : ℝ) ^ 4 := by
                rw [mul_pow, pow_zero, mul_one]; ring
            _ ≤ M * B ^ d * 4 ^ 0 / (d : ℝ) ^ 4 := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB_ge1 d)
                  (le_of_lt hM_pos)
      | succ r' ihr =>
          have hr : 1 ≤ r' + 1 := by omega
          have hN_eq := hrec.2 d (r' + 1) hd hr hrd
          rw [hN_eq]
          unfold chRecurrenceRHS
          rw [add_div]
          -- Part A: linear term ≤ (1/2) * (M * B^d * 4^(r'+1) / d^4)
          have hlin :
              (2 * (d - (r' + 1) + 1 : ℕ) : ℝ) * N d (r' + 1 - 1) /
                ((d + (r' + 1) - 1).factorial : ℝ) ≤
              (1 / 2) * (M * B ^ d * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
            simp only [Nat.add_sub_cancel]
            have hfac_eq : ((d + r').factorial : ℝ) =
                ((d + r' : ℕ) : ℝ) * ((d + r' - 1).factorial : ℝ) := by
              have h1 : d + r' = (d + r' - 1) + 1 := by omega
              conv_lhs => rw [h1, Nat.factorial_succ]
              push_cast
              have hcast : ((d + r' - 1 : ℕ) : ℝ) + 1 = ((d + r' : ℕ) : ℝ) := by
                exact_mod_cast h1.symm
              rw [hcast]
              push_cast
              rfl
            have hcoeff : (2 * (d - (r' + 1) + 1 : ℕ) : ℝ) / ((d + r' : ℕ) : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((d + r' : ℕ) : ℝ))]
              have hle : d - (r' + 1) + 1 ≤ d + r' := by omega
              have hleR : ((d - (r' + 1) + 1 : ℕ) : ℝ) ≤ ((d + r' : ℕ) : ℝ) := by
                exact_mod_cast hle
              linarith
            have hih_r := ihr (by omega)
            have hfac_pos : (0 : ℝ) < ((d + r' - 1).factorial : ℝ) := by positivity
            have hN_nonneg : 0 ≤ N d r' / ((d + r' - 1).factorial : ℝ) :=
              div_nonneg (hrec.1 d r') (le_of_lt hfac_pos)
            calc (2 * (d - (r' + 1) + 1 : ℕ) : ℝ) * N d r' / ((d + r').factorial : ℝ)
                = ((2 * (d - (r' + 1) + 1 : ℕ) : ℝ) / ((d + r' : ℕ) : ℝ)) *
                    (N d r' / ((d + r' - 1).factorial : ℝ)) := by
                  rw [hfac_eq]; ring
              _ ≤ 2 * (N d r' / ((d + r' - 1).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcoeff hN_nonneg
              _ ≤ 2 * (M * B ^ d * 4 ^ r' / (d : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_left hih_r (by norm_num)
              _ = (1 / 2) * (M * B ^ d * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
                  rw [pow_succ]; ring
          -- Part B: nonlinear sum ≤ (1/2) * (M * B^d * 4^(r'+1) / d^4)
          have hnonlin :
              (∑ l ∈ Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)),
                ∑ p ∈ validSplit d (r' + 1) l,
                  (1 / (symOrder d l p.1 p.2 : ℝ)) *
                  (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                  ∏ i : Fin l,
                    ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                      ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                ((d + (r' + 1) - 1).factorial : ℝ) ≤
              (1 / 2) * (M * B ^ d * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            simp only [← div_eq_mul_inv]
            have hterm : ∀ l ∈ Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)),
                (∑ p ∈ validSplit d (r' + 1) l,
                  (1 / (symOrder d l p.1 p.2 : ℝ)) *
                  (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                  ∏ i : Fin l,
                    ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                      ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                  ((d + (r' + 1) - 1).factorial : ℝ) ≤
                ((64 * M) ^ l / (l.factorial : ℝ)) * (B ^ (d - 2) * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
              intro l hl
              rw [Finset.mem_Icc] at hl
              have hl1 : 1 ≤ l := hl.1
              have hd4 : 4 ≤ d := by omega
              have hld2 : l ≤ d - 2 := by omega
              have hfac_ratio :
                  (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) /
                    ((d + (r' + 1) - 1).factorial : ℝ) =
                  1 / (((d + r' : ℕ) : ℝ) * ((l + 2).factorial : ℝ)) := by
                have h1 : d + (r' + 1) - 1 = (d + (r' + 1) - 2) + 1 := by omega
                have h2 : d + (r' + 1) - 1 = d + r' := by omega
                have hfac : ((d + (r' + 1) - 1).factorial : ℝ) =
                    ((d + r' : ℕ) : ℝ) * ((d + (r' + 1) - 2).factorial : ℝ) := by
                  conv_lhs => rw [h1, Nat.factorial_succ]
                  push_cast
                  have : (d + (r' + 1) - 2 : ℕ) + 1 = d + r' := by omega
                  rw [show ((d + (r' + 1) - 2 : ℕ) : ℝ) + 1 = ((d + r' : ℕ) : ℝ) by
                    exact_mod_cast this]
                  push_cast
                  rfl
                rw [hfac]
                have hfpos : ((d + (r' + 1) - 2).factorial : ℝ) ≠ 0 := by positivity
                have hdpos : ((d + r' : ℕ) : ℝ) ≠ 0 := by positivity
                have hlpos : ((l + 2).factorial : ℝ) ≠ 0 := by positivity
                field_simp
              -- Bound each term p ∈ validSplit d (r'+1) l
              have hp_bound : ∀ p ∈ validSplit d (r' + 1) l,
                  (1 / (symOrder d l p.1 p.2 : ℝ)) *
                    (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                    (∏ i : Fin l,
                      ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                        ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                    ((d + (r' + 1) - 1).factorial : ℝ) ≤
                  (1 / (((d + r' : ℕ) : ℝ) * ((l + 2).factorial : ℝ))) *
                    ((2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l) *
                      ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3)) := by
                intro p hp
                have hp' := hp
                unfold validSplit at hp'
                rw [Finset.mem_filter] at hp'
                have hcond := hp'.2.1
                have hsum_d := hp'.2.2.1
                have hsum_r := hp'.2.2.2
                have hprod_bound :
                    ∏ i : Fin l,
                      ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                        ((p.1 i + p.2 i - 1).factorial : ℝ)) ≤
                    (2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l) *
                      ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) := by
                  have hfactor : ∀ i : Fin l,
                      (2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                        ((p.1 i + p.2 i - 1).factorial : ℝ) ≤
                      (2 * M) * B ^ (p.1 i) * 4 ^ (p.2 i) * (1 / ((p.1 i : ℝ) ^ 3)) := by
                    intro i
                    have hi_lt : p.1 i < d := validSplit_ds_lt hp hd i
                    have hi_ge : 1 ≤ p.1 i := by have := (hcond i).1; have := (hcond i).2; omega
                    have hi_le : p.2 i ≤ p.1 i := (hcond i).2
                    have hih_i := ih (p.1 i) hi_lt (p.2 i) hi_ge hi_le
                    have hpi_pos : (0 : ℝ) < (p.1 i : ℝ) := by positivity
                    have hri_le : (p.2 i : ℝ) ≤ (p.1 i : ℝ) := by exact_mod_cast hi_le
                    have hN_nonneg : 0 ≤ N (p.1 i) (p.2 i) / ((p.1 i + p.2 i - 1).factorial : ℝ) :=
                      div_nonneg (hrec.1 (p.1 i) (p.2 i)) (by positivity)
                    calc (2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                            ((p.1 i + p.2 i - 1).factorial : ℝ)
                        = (2 * (p.2 i : ℝ)) *
                            (N (p.1 i) (p.2 i) / ((p.1 i + p.2 i - 1).factorial : ℝ)) := by ring
                      _ ≤ (2 * (p.1 i : ℝ)) *
                            (M * B ^ (p.1 i) * 4 ^ (p.2 i) / ((p.1 i : ℝ) ^ 4)) := by
                          apply mul_le_mul (by linarith) hih_i hN_nonneg (by positivity)
                      _ = (2 * M) * B ^ (p.1 i) * 4 ^ (p.2 i) * (1 / ((p.1 i : ℝ) ^ 3)) := by
                          field_simp
                  calc ∏ i : Fin l,
                          ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                            ((p.1 i + p.2 i - 1).factorial : ℝ))
                      ≤ ∏ i : Fin l,
                          ((2 * M) * B ^ (p.1 i) * 4 ^ (p.2 i) * (1 / ((p.1 i : ℝ) ^ 3))) := by
                        apply Finset.prod_le_prod
                        · intro i _
                          exact div_nonneg (mul_nonneg (by positivity) (hrec.1 (p.1 i) (p.2 i)))
                            (by positivity)
                        · intro i _; exact hfactor i
                    _ = (∏ _i : Fin l, (2 * M)) * (∏ i : Fin l, B ^ (p.1 i)) *
                        (∏ i : Fin l, (4 : ℝ) ^ (p.2 i)) *
                        (∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3)) := by
                        simp only [Finset.prod_mul_distrib]
                    _ = (2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l) *
                        ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) := by
                        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                            Finset.prod_pow_eq_pow_sum, hsum_d,
                            Finset.prod_pow_eq_pow_sum, hsum_r]
                have hsym := one_div_symOrder_le_one d l p.1 p.2
                have hprod_nonneg : 0 ≤ ∏ i : Fin l,
                    ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                      ((p.1 i + p.2 i - 1).factorial : ℝ)) :=
                  Finset.prod_nonneg (fun i _ =>
                    div_nonneg (mul_nonneg (by positivity) (hrec.1 (p.1 i) (p.2 i)))
                      (by positivity))
                calc (1 / (symOrder d l p.1 p.2 : ℝ)) *
                        (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                        (∏ i : Fin l,
                          ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                            ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                        ((d + (r' + 1) - 1).factorial : ℝ)
                    = (1 / (symOrder d l p.1 p.2 : ℝ)) *
                        ((((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) /
                          ((d + (r' + 1) - 1).factorial : ℝ)) *
                        (∏ i : Fin l,
                          ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                            ((p.1 i + p.2 i - 1).factorial : ℝ))) := by ring
                  _ ≤ 1 * (1 / (((d + r' : ℕ) : ℝ) * ((l + 2).factorial : ℝ))) *
                        ((2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l) *
                          ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3)) := by
                      rw [hfac_ratio]
                      apply mul_le_mul _ hprod_bound hprod_nonneg (by positivity)
                      exact mul_le_mul_of_nonneg_right hsym (by positivity)
                  _ = (1 / (((d + r' : ℕ) : ℝ) * ((l + 2).factorial : ℝ))) *
                        ((2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l) *
                          ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3)) := by ring
              -- Sum over p ∈ validSplit by grouping by ds = p.1
              have hsum_p :
                  (∑ p ∈ validSplit d (r' + 1) l,
                    (1 / (symOrder d l p.1 p.2 : ℝ)) *
                    (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                    ∏ i : Fin l,
                      ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                        ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                    ((d + (r' + 1) - 1).factorial : ℝ) ≤
                  (1 / (((d + r' : ℕ) : ℝ) * ((l + 2).factorial : ℝ))) *
                    ((2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l)) *
                    ∑ p ∈ validSplit d (r' + 1) l,
                      ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) := by
                rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
                simp only [← div_eq_mul_inv]
                apply Finset.sum_le_sum
                intro p hp
                have := hp_bound p hp
                linarith
              -- Group ∑ p ∈ validSplit by p.1 ∈ posComps l (d - 2)
              have hsum_ds :
                  ∑ p ∈ validSplit d (r' + 1) l,
                    ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) ≤
                  ((l : ℝ) / ((d - 2 : ℕ) : ℝ)) *
                    ∑ ds ∈ posComps l (d - 2),
                      ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 2) := by
                have hfiber_ds :
                    ∑ p ∈ validSplit d (r' + 1) l,
                      ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) =
                    ∑ ds ∈ posComps l (d - 2),
                      ∑ p ∈ (validSplit d (r' + 1) l).filter (fun p => p.1 = ds),
                        ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) := by
                  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)]
                  intro p hp
                  unfold validSplit at hp
                  rw [Finset.mem_filter] at hp
                  simp only [posComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
                  refine ⟨?_, fun i => by have := (hp.2.1 i).1; have := (hp.2.1 i).2; omega,
                    hp.2.2.1⟩
                  intro i
                  have hle : p.1 i ≤ ∑ j : Fin l, p.1 j :=
                    Finset.single_le_sum (f := p.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  omega
                rw [hfiber_ds, Finset.mul_sum]
                apply Finset.sum_le_sum
                intro ds hds
                simp only [posComps, Finset.mem_filter] at hds
                have hconst :
                    ∑ p ∈ (validSplit d (r' + 1) l).filter (fun p => p.1 = ds),
                      ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) =
                    (((validSplit d (r' + 1) l).filter (fun p => p.1 = ds)).card : ℝ) *
                      ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 3) := by
                  have hcongr :
                      ∑ p ∈ (validSplit d (r' + 1) l).filter (fun p => p.1 = ds),
                        ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) =
                      ∑ _p ∈ (validSplit d (r' + 1) l).filter (fun p => p.1 = ds),
                        ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 3) := by
                    apply Finset.sum_congr rfl
                    intro p hp
                    rw [Finset.mem_filter] at hp
                    rw [hp.2]
                  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
                rw [hconst]
                have hcard_eq :
                    ((validSplit d (r' + 1) l).filter (fun p => p.1 = ds)).card ≤
                    ((Fintype.piFinset (fun _ : Fin l => Finset.range (d + 1))).filter
                      (fun rs => (∀ i : Fin l, 2 ≤ rs i ∧ rs i ≤ ds i) ∧
                        ∑ i : Fin l, rs i = r' + 1 + l)).card := by
                  apply Finset.card_le_card_of_injOn Prod.snd
                  · intro p hp
                    simp only [Finset.mem_coe, Finset.mem_filter, validSplit,
                      Finset.mem_product] at hp ⊢
                    rcases hp with ⟨⟨⟨_, hrs⟩, hcond, _, hsum_r⟩, hpeq⟩
                    rw [hpeq] at hcond
                    exact ⟨hrs, hcond, hsum_r⟩
                  · intro p1 hp1 p2 hp2 heq
                    simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
                    exact Prod.ext (hp1.2.trans hp2.2.symm) heq
                have hcard_bound := Nat.le_trans (Nat.mul_le_mul_right (d - 2) hcard_eq)
                  (card_rs_mul_le hl1 ds hds.2.2)
                have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by
                  have : 0 < d - 2 := by omega
                  positivity
                have hcardR :
                    (((validSplit d (r' + 1) l).filter (fun p => p.1 = ds)).card : ℝ) ≤
                    ((l : ℝ) / ((d - 2 : ℕ) : ℝ)) * (∏ i : Fin l, (ds i : ℝ)) := by
                  rw [div_mul_eq_mul_div, le_div_iff₀ hd2_pos]
                  have hcast :
                      ((((validSplit d (r' + 1) l).filter (fun p => p.1 = ds)).card * (d - 2) : ℕ) : ℝ) ≤
                      (((l * ∏ i : Fin l, ds i : ℕ) : ℝ)) := by
                    exact_mod_cast hcard_bound
                  simpa [Nat.cast_prod] using hcast
                have hprod_cancel :
                    (∏ i : Fin l, (ds i : ℝ)) * (∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 3)) =
                    ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 2) := by
                  rw [← Finset.prod_mul_distrib]
                  apply Finset.prod_congr rfl
                  intro i _
                  have hdi : (ds i : ℝ) ≠ 0 := by
                    have := hds.2.1 i
                    positivity
                  field_simp
                calc (((validSplit d (r' + 1) l).filter (fun p => p.1 = ds)).card : ℝ) *
                        ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 3)
                    ≤ (((l : ℝ) / ((d - 2 : ℕ) : ℝ)) * (∏ i : Fin l, (ds i : ℝ))) *
                        ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 3) :=
                      mul_le_mul_of_nonneg_right hcardR (Finset.prod_nonneg (fun _ _ => by positivity))
                  _ = ((l : ℝ) / ((d - 2 : ℕ) : ℝ)) *
                        ∏ i : Fin l, (1 : ℝ) / ((ds i : ℝ) ^ 2) := by
                      rw [mul_assoc, hprod_cancel]
              have hconv_ds := inv_sq_conv l (d - 2) hl1 hld2
              have hl_fac : (l : ℝ) / ((l + 2).factorial : ℝ) ≤ 1 / (l.factorial : ℝ) := by
                have hfac2 : ((l + 2).factorial : ℝ) =
                    ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
                  rw [Nat.factorial_succ, Nat.factorial_succ]
                  push_cast
                  ring
                rw [hfac2, div_le_div_iff₀ (by positivity) (by positivity)]
                have hle : (l : ℝ) ≤ ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) := by
                  push_cast
                  nlinarith
                nlinarith [show (0 : ℝ) < (l.factorial : ℝ) by positivity]
              have hd_denom :
                  (1 : ℝ) / (((d + r' : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) ^ 3) ≤ 8 / ((d : ℝ) ^ 4) := by
                have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 0 < d - 2)
                have hdr_pos : (0 : ℝ) < ((d + r' : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 0 < d + r')
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have h1 : (d : ℝ) ≤ ((d + r' : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + r')
                have h2 : (d : ℝ) ≤ 2 * ((d - 2 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : d ≤ 2 * (d - 2))
                have h3 : (d : ℝ) ^ 3 ≤ 8 * ((d - 2 : ℕ) : ℝ) ^ 3 := by
                  have := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) d) h2 3
                  linarith [show (2 * ((d - 2 : ℕ) : ℝ)) ^ 3 = 8 * ((d - 2 : ℕ) : ℝ) ^ 3 by ring]
                nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 3, pow_pos hd2_pos 3]
              have hpow8 : (8 : ℝ) * (8 : ℝ) ^ (l - 1) * (2 * M) ^ l * 4 ^ l = (64 * M) ^ l := by
                have h8 : (8 : ℝ) * (8 : ℝ) ^ (l - 1) = (8 : ℝ) ^ l := by
                  rw [← pow_succ', show l - 1 + 1 = l by omega]
                calc (8 : ℝ) * (8 : ℝ) ^ (l - 1) * (2 * M) ^ l * 4 ^ l
                    = (8 : ℝ) ^ l * (2 * M) ^ l * 4 ^ l := by rw [h8]
                  _ = (8 * (2 * M) * 4) ^ l := by rw [← mul_pow, ← mul_pow]
                  _ = (64 * M) ^ l := by ring_nf
              have hsum_combined :
                  ∑ p ∈ validSplit d (r' + 1) l,
                    ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3) ≤
                  ((l : ℝ) * (8 : ℝ) ^ (l - 1)) / (((d - 2 : ℕ) : ℝ) ^ 3) := by
                calc ∑ p ∈ validSplit d (r' + 1) l,
                        ∏ i : Fin l, (1 : ℝ) / ((p.1 i : ℝ) ^ 3)
                    ≤ ((l : ℝ) / ((d - 2 : ℕ) : ℝ)) * ((8 : ℝ) ^ (l - 1) / (((d - 2 : ℕ) : ℝ) ^ 2)) :=
                      le_trans hsum_ds (mul_le_mul_of_nonneg_left hconv_ds (by positivity))
                  _ = ((l : ℝ) * (8 : ℝ) ^ (l - 1)) / (((d - 2 : ℕ) : ℝ) ^ 3) := by ring
              calc (∑ p ∈ validSplit d (r' + 1) l,
                      (1 / (symOrder d l p.1 p.2 : ℝ)) *
                      (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                      ∏ i : Fin l,
                        ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                          ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                    ((d + (r' + 1) - 1).factorial : ℝ)
                  ≤ (1 / (((d + r' : ℕ) : ℝ) * ((l + 2).factorial : ℝ))) *
                      ((2 * M) ^ l * B ^ (d - 2) * 4 ^ (r' + 1 + l)) *
                      (((l : ℝ) * (8 : ℝ) ^ (l - 1)) / (((d - 2 : ℕ) : ℝ) ^ 3)) :=
                    le_trans hsum_p (mul_le_mul_of_nonneg_left hsum_combined (by positivity))
                _ = ((l : ℝ) / ((l + 2).factorial : ℝ)) *
                      (1 / (((d + r' : ℕ) : ℝ) * (((d - 2 : ℕ) : ℝ) ^ 3))) *
                      ((8 : ℝ) ^ (l - 1) * (2 * M) ^ l * 4 ^ l * B ^ (d - 2) * 4 ^ (r' + 1)) := by
                    rw [pow_add]; ring
                _ ≤ (1 / (l.factorial : ℝ)) * (8 / ((d : ℝ) ^ 4)) *
                      ((8 : ℝ) ^ (l - 1) * (2 * M) ^ l * 4 ^ l * B ^ (d - 2) * 4 ^ (r' + 1)) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul hl_fac hd_denom (by positivity) (by positivity)
                _ = (((8 : ℝ) * (8 : ℝ) ^ (l - 1) * (2 * M) ^ l * 4 ^ l) / (l.factorial : ℝ)) *
                      (B ^ (d - 2) * 4 ^ (r' + 1) / ((d : ℝ) ^ 4)) := by ring
                _ = ((64 * M) ^ l / (l.factorial : ℝ)) *
                      (B ^ (d - 2) * 4 ^ (r' + 1) / ((d : ℝ) ^ 4)) := by rw [hpow8]
            have hsum_l :
                ∑ l ∈ Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)),
                  (∑ p ∈ validSplit d (r' + 1) l,
                    (1 / (symOrder d l p.1 p.2 : ℝ)) *
                    (((d + (r' + 1) - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
                    ∏ i : Fin l,
                      ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) /
                        ((p.1 i + p.2 i - 1).factorial : ℝ))) /
                    ((d + (r' + 1) - 1).factorial : ℝ) ≤
                (∑ l ∈ Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)),
                  (64 * M) ^ l / (l.factorial : ℝ)) *
                  (B ^ (d - 2) * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum hterm
            have hexp_sum :
                ∑ l ∈ Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)),
                  (64 * M) ^ l / (l.factorial : ℝ) ≤
                Real.exp (64 * M) := by
              have hsub : Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)) ⊆
                  Finset.range (min (r' + 1) (d - (r' + 1) - 2) + 1) := by
                intro l hl
                rw [Finset.mem_Icc] at hl
                rw [Finset.mem_range]
                omega
              exact le_trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                (Real.sum_le_exp_of_nonneg (by positivity) _)
            by_cases hempty : min (r' + 1) (d - (r' + 1) - 2) = 0
            · have hIcc_empty : Finset.Icc 1 (min (r' + 1) (d - (r' + 1) - 2)) = ∅ := by
                rw [hempty]; rfl
              rw [hIcc_empty, Finset.sum_empty]
              positivity
            · have hd2 : 2 ≤ d := by omega
              have hB_pow : B ^ d = B ^ 2 * B ^ (d - 2) := by
                rw [← pow_add, show 2 + (d - 2) = d by omega]
              have hexp_ge1 : (1 : ℝ) ≤ Real.exp (64 * M) := Real.one_le_exp (by positivity)
              have hB2 : 2 * Real.exp (64 * M) ≤ B ^ 2 := by
                nlinarith [hB_ge2, hexp_ge1]
              have hfinal : Real.exp (64 * M) * (B ^ (d - 2) * 4 ^ (r' + 1) / (d : ℝ) ^ 4) ≤
                  (1 / 2) * (M * B ^ d * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
                rw [hB_pow]
                have hcoef : Real.exp (64 * M) ≤ (1 / 2) * (M * B ^ 2) := by
                  nlinarith [hB2, hM1, hexp_ge1]
                calc Real.exp (64 * M) * (B ^ (d - 2) * 4 ^ (r' + 1) / (d : ℝ) ^ 4)
                    ≤ ((1 / 2) * (M * B ^ 2)) * (B ^ (d - 2) * 4 ^ (r' + 1) / (d : ℝ) ^ 4) :=
                      mul_le_mul_of_nonneg_right hcoef (by positivity)
                  _ = (1 / 2) * (M * (B ^ 2 * B ^ (d - 2)) * 4 ^ (r' + 1) / (d : ℝ) ^ 4) := by
                      ring
              exact le_trans hsum_l (le_trans
                (mul_le_mul_of_nonneg_right hexp_sum (by positivity)) hfinal)
          linarith

/-! ### Section 5: Asymptotic consequences and assembly of `main` -/

private lemma factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast Nat.factorial_le_pow n

private lemma bounds_from_normalized {N : ℕ → ℕ → ℝ} (hrec : SatisfiesCHRecurrence N)
    {M0 B0 : ℝ} (hM0 : 0 < M0) (hB0 : 0 < B0)
    (hb : ∀ d, 1 ≤ d → N d 0 ≤ M0 * B0 ^ d * ((d - 1).factorial : ℝ)) :
    (∃ C : ℝ, 1 ≤ C ∧
      ∀ d r, 1 ≤ d → r ≤ d → N d r ≤ C ^ d * ((d + r - 1).factorial : ℝ)) ∧
    (∃ K : ℝ, 0 ≤ K ∧
      ∀ d r, 1 ≤ d → r ≤ d →
        Real.log (N d r) ≤ 2 * (d : ℝ) * Real.log (d : ℝ) + K * (d : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ D : ℕ, 2 ≤ D ∧
        ∀ d r, D ≤ d → r ≤ d →
          Real.log (N d r) / (2 * (d : ℝ) * Real.log (d : ℝ)) ≤ 1 + ε) := by
  let M : ℝ := max M0 1
  let B : ℝ := max (16 * B0) (2 * Real.exp (64 * M))
  have hnorm := normalized_bound hrec hM0 hB0 hb
  have hM1 : (1 : ℝ) ≤ M := le_max_right M0 1
  have hB1 : (1 : ℝ) ≤ B := by
    have hexp : (1 : ℝ) ≤ Real.exp (64 * M) := Real.one_le_exp (by positivity)
    exact le_trans (by linarith) (le_max_right (16 * B0) (2 * Real.exp (64 * M)))
  let C : ℝ := 4 * M * B
  have hC1 : (1 : ℝ) ≤ C := by nlinarith
  have hfac_bound : ∀ d r, 1 ≤ d → r ≤ d → N d r ≤ C ^ d * ((d + r - 1).factorial : ℝ) := by
    intro d r hd hrd
    have h1 := hnorm d r hd hrd
    have hfac_pos : (0 : ℝ) < ((d + r - 1).factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos] at h1
    have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact one_le_pow₀ this
    have hMpow : M ≤ M ^ d := by
      simpa using pow_le_pow_right₀ hM1 hd
    have h4pow : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hrd
    have hcoef : M * B ^ d * 4 ^ r / (d : ℝ) ^ 4 ≤ C ^ d := by
      calc M * B ^ d * 4 ^ r / (d : ℝ) ^ 4
          ≤ M * B ^ d * 4 ^ r := div_le_self (by positivity) hd4
        _ ≤ M ^ d * B ^ d * 4 ^ d := by
            apply mul_le_mul _ h4pow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hMpow (by positivity)
        _ = C ^ d := by
            dsimp only [C]
            rw [mul_pow, mul_pow]
            ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef (le_of_lt hfac_pos))
  let K : ℝ := Real.log (4 * C)
  have hK0 : 0 ≤ K := Real.log_nonneg (by linarith)
  have hlog_bound : ∀ d r, 1 ≤ d → r ≤ d →
      Real.log (N d r) ≤ 2 * (d : ℝ) * Real.log (d : ℝ) + K * (d : ℝ) := by
    intro d r hd hrd
    by_cases hN0 : N d r = 0
    · rw [hN0, Real.log_zero]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
      positivity
    · have hNpos : 0 < N d r := lt_of_le_of_ne (hrec.1 d r) (Ne.symm hN0)
      have hfac_le : ((d + r - 1).factorial : ℝ) ≤ (4 : ℝ) ^ d * (d : ℝ) ^ (2 * d) := by
        have hle1 : (d + r - 1).factorial ≤ (2 * d).factorial :=
          Nat.factorial_le (by omega)
        have hle2 : ((2 * d).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) :=
          factorial_le_pow_self (2 * d)
        calc ((d + r - 1).factorial : ℝ)
            ≤ ((2 * d).factorial : ℝ) := by exact_mod_cast hle1
          _ ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) := hle2
          _ = ((2 : ℝ) * (d : ℝ)) ^ (2 * d) := by push_cast; rfl
          _ = (2 : ℝ) ^ (2 * d) * (d : ℝ) ^ (2 * d) := by rw [mul_pow]
          _ = (4 : ℝ) ^ d * (d : ℝ) ^ (2 * d) := by
              rw [pow_mul]; norm_num
      have hN_le : N d r ≤ (4 * C) ^ d * (d : ℝ) ^ (2 * d) := by
        calc N d r
            ≤ C ^ d * ((d + r - 1).factorial : ℝ) := hfac_bound d r hd hrd
          _ ≤ C ^ d * ((4 : ℝ) ^ d * (d : ℝ) ^ (2 * d)) :=
              mul_le_mul_of_nonneg_left hfac_le (by positivity)
          _ = (4 * C) ^ d * (d : ℝ) ^ (2 * d) := by rw [mul_pow (4 : ℝ) C d]; ring
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      calc Real.log (N d r)
          ≤ Real.log ((4 * C) ^ d * (d : ℝ) ^ (2 * d)) :=
            Real.log_le_log hNpos hN_le
        _ = Real.log ((4 * C) ^ d) + Real.log ((d : ℝ) ^ (2 * d)) :=
            Real.log_mul (by positivity) (by positivity)
        _ = (d : ℝ) * Real.log (4 * C) + ((2 * d : ℕ) : ℝ) * Real.log (d : ℝ) := by
            rw [Real.log_pow, Real.log_pow]
        _ = 2 * (d : ℝ) * Real.log (d : ℝ) + K * (d : ℝ) := by
            push_cast; dsimp only [K]; ring
  refine ⟨⟨C, hC1, hfac_bound⟩, ⟨K, hK0, hlog_bound⟩, ?_⟩
  intro ε hε
  let D : ℕ := max 2 (Nat.ceil (Real.exp (K / (2 * ε))))
  refine ⟨D, le_max_left _ _, ?_⟩
  intro d r hdD hrd
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hdD
  have hd1 : 1 ≤ d := by omega
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hden_pos : 0 < 2 * (d : ℝ) * Real.log (d : ℝ) := by positivity
  have hexp_le : Real.exp (K / (2 * ε)) ≤ (d : ℝ) := by
    have hceil : Real.exp (K / (2 * ε)) ≤ (Nat.ceil (Real.exp (K / (2 * ε))) : ℝ) :=
      Nat.le_ceil _
    have hD_le : (Nat.ceil (Real.exp (K / (2 * ε))) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_trans (le_max_right 2 _) hdD
    exact le_trans hceil hD_le
  have hK_le : K / (2 * ε) ≤ Real.log (d : ℝ) := by
    rw [← Real.log_exp (K / (2 * ε))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hK_mul : K ≤ 2 * ε * Real.log (d : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hK_le
    linarith
  have hlog := hlog_bound d r hd1 hrd
  rw [div_le_iff₀ hden_pos]
  nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]

end OMA.P_mo_233428

theorem OMA.solution : type_of% @OMA.S_mo_233428.main := by
  refine ⟨fun b hb => OMA.P_mo_233428.chSol_exists_unique b hb, ?_⟩
  intro N hrec ⟨M0, B0, hM0, hB0, hb⟩
  exact OMA.P_mo_233428.bounds_from_normalized hrec hM0 hB0 hb
