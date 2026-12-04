import OMAStatements.S_mo_97782

open OMA.S_mo_97782 Finset

namespace OMA.X_mo_97782

private lemma avmono {f g : Site → ℝ} (h : ∀ z, f z ≤ g z) (z) : average f z ≤ average g z :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun d _ => h (advance z d))) (by norm_num)

private lemma avconst (c : ℝ) (z) : average (fun _ => c) z = c := by simp [average,Move]

private lemma avadd (f g : Site → ℝ) (z) :
    average (fun z => f z + g z) z = average f z + average g z := by
  simp only [average,Finset.sum_add_distrib,add_div]

private lemma avscale (a : ℝ) (f : Site → ℝ) (z) :
    average (fun z => a * f z) z = a * average f z := by
  simp [average,← Finset.mul_sum]; ring

private lemma word_split (k : ℕ) (f : (Fin (k+1) → Move) → ℝ) :
    wordMean (k+1) f = (∑ d : Move, wordMean k (fun v => f (Fin.cons d v))) / 4 := by
  unfold wordMean
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Move)).sum_comp f,Fintype.sum_prod_type,← Finset.sum_div]
  change ((∑ d : Move, ∑ v : Fin k → Move, f (Fin.cons d v)) / 4^(k+1)) = _
  rw [pow_succ]; ring

private lemma word_value (L : ℕ) (h : Site) (k : ℕ) (z : Site) :
    wordMean k (pathHit L h k z) = value L h k z := by
  induction k generalizing z with
  | zero => simp [wordMean,pathHit,value]
  | succ k ih =>
    rw [word_split,value]; by_cases hz : trap L z
    · simp [pathHit,hz,wordMean,Move,Fintype.card_fun]
    · simpa [pathHit,hz,average] using congrArg (fun f : Move → ℝ => (∑ d, f d)/4)
        (funext (fun d => ih (advance z d)))

private noncomputable def alive (L : ℕ) : ℕ → Site → ℝ
  | 0,z => if trap L z then 0 else 1
  | k+1,z => if trap L z then 0 else average (alive L k) z

private lemma alive_trap (L k z) (hz : trap L z) : alive L k z = 0 := by
  cases k <;> simp [alive,hz]

private lemma alive_bounds (L k z) : 0 ≤ alive L k z ∧ alive L k z ≤ 1 := by
  induction k generalizing z with
  | zero => simp only [alive]; split_ifs <;> norm_num
  | succ k ih =>
    rw [alive]; split_ifs
    · norm_num
    · exact ⟨(avmono (fun t => (ih t).1) z).trans_eq' (avconst 0 z),
        (avmono (fun t => (ih t).2) z).trans_eq (avconst 1 z)⟩

private lemma path_bound (L : ℕ) (a b : ℤ) (r s k : ℕ) (h : r+s ≤ k) :
    alive L k ((L:ℤ)*a+r,(L:ℤ)*b+s) ≤ 1-(1/4:ℝ)^k := by
  induction k generalizing r s with
  | zero =>
    have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    simp [hr,hs,alive,trap]
  | succ k ih =>
    let z : Site := ((L:ℤ)*a+r,(L:ℤ)*b+s)
    change alive L (k+1) z ≤ _
    by_cases hz : trap L z
    · rw [alive_trap L _ _ hz]
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have step : ∃ d : Move, alive L k (advance z d) ≤ 1-(1/4:ℝ)^k := by
      cases r with
      | succ r =>
        refine ⟨1,?_⟩
        simpa [z,advance,Move,← add_assoc] using (ih r s (by omega))
      | zero =>
        cases s with
        | succ s =>
          refine ⟨3,?_⟩
          simpa [z,advance,Move,← add_assoc] using ih 0 s (by omega)
        | zero => exact (hz (by simp [z,trap])).elim
    obtain ⟨d,hd⟩ := step
    rw [alive,if_neg hz,average,pow_succ]
    have hb (i : Move) := (alive_bounds L k (advance z i)).2
    have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> decide
    rcases cases with rfl|rfl|rfl|rfl <;> simp only [Fin.sum_univ_four] <;> linarith [hb 0,hb 1,hb 2,hb 3]

end OMA.X_mo_97782
open OMA.X_mo_97782
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_97782.main := by
  classical
  intro L hL w j
  let b := 2*L
  let h := target L w
  let q : ℝ := 1-(1/4:ℝ)^b
  have hq : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have vals (k z) : 0 ≤ value L h k z ∧ value L h k z ≤ 1 := by
    induction k generalizing z with
    | zero => simp only [value,payout]; split_ifs <;> norm_num
    | succ k ih =>
      rw [value]; split_ifs
      · simp only [payout]; split_ifs <;> norm_num
      · exact ⟨(avmono (fun t => (ih t).1) z).trans_eq' (avconst 0 z),
          (avmono (fun t => (ih t).2) z).trans_eq (avconst 1 z)⟩
  have diff (k t : ℕ) (z) : value L h t z ≤ value L h k z + alive L k z := by
    induction k generalizing t z with
    | zero =>
      rw [value,alive]; by_cases hz : trap L z
      · cases t <;> simp [value,hz]
      · simpa [hz] using (vals t z).2
    | succ k ih =>
      rw [value,alive]; by_cases hz : trap L z
      · cases t <;> simp [value,hz]
      · simp only [hz,if_false]
        cases t with
        | zero =>
          simp [value,hz]
          exact add_nonneg ((avmono (fun t => (vals k t).1) z).trans_eq' (avconst 0 z))
            ((avmono (fun t => (alive_bounds L k t).1) z).trans_eq' (avconst 0 z))
        | succ t =>
          rw [value,if_neg hz,← avadd]
          exact avmono (ih t) z
  have block (z : Site) : alive L b z ≤ q := by
    let R (a : ℤ) := (a % (L:ℤ)).toNat
    have hl : (0:ℤ) < L := by exact_mod_cast hL
    have hR (a : ℤ) : (R a : ℤ) = a % L := Int.toNat_of_nonneg (Int.emod_nonneg _ hl.ne')
    have hRl (a : ℤ) : R a < L := by exact_mod_cast ((hR a).trans_lt (Int.emod_lt_of_pos _ hl))
    have hd (a : ℤ) : (L:ℤ) * (a/(L:ℤ)) + (R a : ℤ) = a := by
      rw [hR,add_comm,Int.emod_add_mul_ediv]
    have hs := path_bound L (z.1/(L:ℤ)) (z.2/(L:ℤ)) (R z.1) (R z.2) b
      (by dsimp [b]; have := hRl z.1; have := hRl z.2; omega)
    simpa [hd,q] using hs
  have iter (j : ℕ) (z) : alive L (j*b) z ≤ q^j := by
    induction j generalizing z with
    | zero => simpa using (alive_bounds L 0 z).2
    | succ j ih =>
      have inner (k z) : alive L (j*b+k) z ≤ q^j * alive L k z := by
        induction k generalizing z with
        | zero =>
          by_cases hz : trap L z
          · simp [hz,alive_trap L _ _ hz,alive]
          · simpa [alive,hz] using ih z
        | succ k ihk =>
          rw [← Nat.add_assoc,alive,alive]; by_cases hz : trap L z
          · simp [hz]
          · simp only [hz,if_false]
            rw [← avscale]; exact avmono ihk z
      rw [Nat.succ_mul,pow_succ]
      exact (inner b z).trans (mul_le_mul_of_nonneg_left (block z) (pow_nonneg hq _))
  have eqv (k) : wordMean (k+1) (fun v => pathHit L h k (advance (0,0) (v 0))
      (fun i => v i.succ)) = average (value L h k) (0,0) := by
    rw [word_split]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change (∑ d : Move, wordMean k (pathHit L h k (advance (0,0) d))) / 4 = _
    simp_rw [word_value]; rfl
  unfold windingProbability
  change _ ≤ ⨆ k, wordMean (k+1) (fun v => pathHit L h k (advance (0,0) (v 0)) (fun i => v i.succ)) ∧
    (⨆ k, wordMean (k+1) (fun v => pathHit L h k (advance (0,0) (v 0)) (fun i => v i.succ))) ≤ _
  simp_rw [eqv]
  refine ⟨le_ciSup (f := fun k => average (value L h k) (0,0)) ⟨1,?_⟩ (j*b),ciSup_le (fun k => ?_)⟩
  · rintro _ ⟨k,rfl⟩
    exact (avmono (fun z => (vals k z).2) _).trans_eq (avconst 1 _)
  · have hh (z) := (diff (j*b) k z).trans (add_le_add (le_refl (value L h (j*b) z)) (iter j z))
    simpa [avadd,avconst,h,b,q] using avmono hh (0,0)
