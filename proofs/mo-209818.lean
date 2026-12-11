import OMAStatements.S_mo_209818
import Mathlib

-- Problem: mo-209818
-- Upstream: https://mathoverflow.net/questions/209818
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


open OMA.S_mo_209818 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_209818.main := by
  classical
  have hDec : Decoder := by
    intro K I _ _ E hirr hmon m D B A r d a e hA hinj hd hD hB
    classical
    have hE1 : E ≠ 1 := fun h => hirr.out.not_isUnit (h ▸ isUnit_one)
    -- interpolation
    obtain ⟨c, hc0, hcint⟩ : ∃ c : I → K, c ≠ 0 ∧ interpolates A r d a c := by
      let M : Matrix A I K := fun x i => (x : K) ^ d i * ∏ j, r x j ^ a i j
      have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
        LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hA)
      obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hker
      refine ⟨c, hc0, fun x hx => ?_⟩
      have h1 := congrFun (LinearMap.mem_ker.mp hc) ⟨x, hx⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, M] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrep : ∀ w : AdjoinRoot E, AdjoinRoot.mk E (representative E w) = w := by
      intro w
      unfold representative
      have hg := Classical.choose_spec (AdjoinRoot.mk_surjective w)
      set g := Classical.choose (AdjoinRoot.mk_surjective w)
      rw [← hg]
      apply AdjoinRoot.mk_eq_mk.mpr
      exact ⟨-(g /ₘ E), by linear_combination modByMonic_add_div g E⟩
    -- nonvanishing
    have hQ0 : collapsed E d a e c ≠ 0 := by
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hc0
      intro hQ
      have h1 := congrArg (fun q => coeff q (powerWeight (a i0) e)) hQ
      simp only [collapsed, finset_sum_coeff, coeff_monomial, coeff_zero] at h1
      have h2 : AdjoinRoot.mk E (∑ i, if powerWeight (a i) e = powerWeight (a i0) e then
          monomial (d i) (c i) else 0) = 0 := by
        rw [map_sum, ← h1]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      set p := ∑ i, if powerWeight (a i) e = powerWeight (a i0) e then
          monomial (d i) (c i) else 0 with hp
      have hpdeg : p ∈ degreeLT K E.natDegree := by
        apply Submodule.sum_mem
        intro i _
        split_ifs
        · rw [mem_degreeLT]
          exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hd i)
        · exact Submodule.zero_mem _
      have hpc : p.coeff (d i0) = c i0 := by
        rw [hp, finset_sum_coeff, Finset.sum_eq_single i0]
        · simp
        · intro i _ hi
          split_ifs with h
          · rw [coeff_monomial, if_neg]
            intro hdd
            exact hi (hinj (Prod.ext hdd h))
          · simp
        · simp
      have hp0 : p = 0 := by
        apply eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.mp h2)
        rw [mem_degreeLT] at hpdeg
        rwa [degree_eq_natDegree hmon.ne_zero]
      rw [hp0, coeff_zero] at hpc
      exact hi0 hpc.symm
    have hQdeg : (collapsed E d a e c).natDegree ≤ B := by
      unfold collapsed
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_monomial_le _).trans (hB i)
    have hkey : ∀ z, D < (agreements A r (encoded E e z)).card →
        (collapsed E d a e c).eval z = 0 := by
      intro z hz
      let g : Fin m → K[X] := fun j => representative E (z ^ e j)
      have hg : ∀ j, AdjoinRoot.mk E (g j) = z ^ e j := fun j => hrep _
      have hgdeg : ∀ j, (g j).natDegree ≤ E.natDegree - 1 := by
        intro j
        have := natDegree_modByMonic_lt (Classical.choose (AdjoinRoot.mk_surjective (z ^ e j))) hmon hE1
        show (representative E (z ^ e j)).natDegree ≤ _
        unfold representative
        omega
      let P : K[X] := ∑ i, C (c i) * X ^ (d i) * ∏ j, (g j) ^ (a i j)
      have hPdeg : P.natDegree ≤ D := by
        apply natDegree_sum_le_of_forall_le
        intro i _
        refine le_trans ?_ (hD i)
        refine (natDegree_mul_le).trans ?_
        gcongr
        · refine (natDegree_C_mul_le _ _).trans ?_
          simp
        · refine (natDegree_prod_le _ _).trans ?_
          unfold powerWeight
          apply Finset.sum_le_sum
          intro j _
          refine (natDegree_pow_le).trans ?_
          gcongr
          exact hgdeg j
      have hProots : ∀ x ∈ agreements A r (encoded E e z), P.eval x = 0 := by
        intro x hx
        simp only [agreements, Finset.mem_filter] at hx
        obtain ⟨hxA, hxr⟩ := hx
        rw [← hcint x hxA]
        simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_prod]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hxr]
        rfl
      have hP0 : P = 0 :=
        eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ hProots (lt_of_le_of_lt hPdeg hz)
      have hev : (collapsed E d a e c).eval z = AdjoinRoot.mk E P := by
        simp only [collapsed, eval_finset_sum, eval_monomial, P, map_sum, map_mul, map_prod,
          map_pow, hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, powerWeight,
          ← Finset.prod_pow_eq_pow_sum]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_mul, mul_comm]
      rw [hev, hP0, map_zero]
    refine ⟨c, hc0, hcint, hQ0, hQdeg, hkey, fun Z hZ => ?_⟩
    calc Z.card ≤ (collapsed E d a e c).roots.toFinset.card := by
          apply Finset.card_le_card
          intro z hz
          rw [Multiset.mem_toFinset, mem_roots hQ0]
          exact hkey z (hZ z hz)
      _ ≤ (collapsed E d a e c).roots.card := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ ≤ B := hQdeg
  have hdig : ∀ (h m : ℕ), 1 < h → ∀ a b : Fin m → ℕ, (∀ j, a j < h) → (∀ j, b j < h) →
      (∑ j, a j * h ^ j.val + 1 ≤ h ^ m) ∧
      (∑ j, a j * h ^ j.val = ∑ j, b j * h ^ j.val → a = b) := by
    intro h m hh
    induction m with
    | zero => intro a b _ _; exact ⟨by simp, fun _ => funext fun j => j.elim0⟩
    | succ m ih =>
      intro a b ha hb
      have hs : ∀ f : Fin (m+1) → ℕ, ∑ j, f j * h ^ j.val =
          f 0 + h * ∑ j : Fin m, f j.succ * h ^ j.val := by
        intro f
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      obtain ⟨ihA, ihE⟩ := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => ha _) (fun j => hb _)
      refine ⟨?_, fun heq => ?_⟩
      · rw [hs, pow_succ]
        have := ha 0
        nlinarith
      · rw [hs, hs] at heq
        have h0 : a 0 = b 0 := by
          have := congrArg (· % h) heq
          simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at this
          exact this
        rw [h0] at heq
        have h1 := ihE (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel heq))
        funext j
        refine Fin.cases h0 (fun k => congrFun h1 k) j
  have hRad : RadixDecoder := by
    intro K I _ _ E _ hmon m D h A r d a hh hA hinj ha hd hD
    apply hDec K I E hmon m D (h ^ m - 1) A r d a (digitPowers h m) hA _ hd hD
    · intro i
      have := (hdig h m hh (a i) (a i) (ha i) (ha i)).1
      unfold powerWeight digitPowers
      omega
    · intro i k hik
      simp only [Prod.mk.injEq] at hik
      apply hinj
      simp only [Prod.mk.injEq]
      exact ⟨hik.1, (hdig h m hh (a i) (a k) (ha i) (ha k)).2 hik.2⟩
  have hlin : ∀ (m : ℕ) (o : Option (Fin m)) (f : Fin m → ℕ),
      powerWeight (linearMonomial o) f = o.elim 0 f := by
    intro m o f
    cases o with
    | none => simp [powerWeight, linearMonomial]
    | some j => simp [powerWeight, linearMonomial]
  have hCon : ConsecutiveDecoder := by
    intro K I _ _ E _ hmon m D A r d o hA hinj hd hD
    apply hDec K I E hmon m D m A r d _ _ hA _ hd
    · intro i; rw [hlin]; exact hD i
    · intro i; rw [hlin]
      cases o i with
      | none => simp
      | some j => simp [consecutivePowers]
    · intro i k hik
      simp only [Prod.mk.injEq, hlin] at hik
      apply hinj
      simp only [Prod.mk.injEq]
      refine ⟨hik.1, ?_⟩
      have h2 := hik.2
      cases hoi : o i <;> cases hok : o k <;> rw [hoi, hok] at h2 <;>
        simp [consecutivePowers] at h2 ⊢
      all_goals first | omega | exact Fin.ext h2
  have hCol : ConsecutiveCollision := by
    simp [ConsecutiveCollision, powerWeight, consecutivePowers, Fin.sum_univ_two]
  have hCur : CurveIdentity := by
    intro K _ E _ hmon m f e x j
    unfold encoded representative
    congr 1
    apply modByMonic_eq_of_dvd_sub hmon
    apply AdjoinRoot.mk_eq_mk.mp
    rw [Classical.choose_spec (AdjoinRoot.mk_surjective _), map_pow]
  have hSG : StrictGain := by
    refine ⟨⟨fun x => ![x ^ 3, x ^ 5], fun c hc => ?_⟩, ?_⟩
    · let P : (ZMod 7)[X] := ∑ i : Fin 7, C (c i) * X ^ (i : ℕ)
      have hPe : ∀ x ∈ (Finset.univ : Finset (ZMod 7)), P.eval x = 0 := by
        intro x hx
        rw [← hc x hx]
        simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
        simp [Fin.sum_univ_seven, Fin.prod_univ_two, linearX, linearY]
        ring
      have hPd : P.natDegree < (Finset.univ : Finset (ZMod 7)).card := by
        rw [Finset.card_univ, ZMod.card]
        apply Nat.lt_succ_of_le
        apply natDegree_sum_le_of_forall_le
        intro i _
        refine (natDegree_C_mul_le _ _).trans ?_
        simp only [natDegree_X_pow]
        omega
      have hP0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P _ hPe hPd
      funext i
      have := congrArg (fun q => coeff q (i : ℕ)) hP0
      simp only [P, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single i] at this
      · simpa using this
      · intro k _ hk
        rw [if_neg]; · simp
        intro h; exact hk (Fin.ext h).symm
      · simp
    · intro E _ hmon hE2 r
      have hpw : ∀ i, powerWeight (radixY i) (digitPowers 3 2) = ![0, 0, 1, 1, 3, 3, 2, 4, 6] i := by
        intro i; fin_cases i <;> simp [powerWeight, digitPowers, radixY, Fin.sum_univ_two]
      have hpw1 : ∀ i, powerWeight (radixY i) (fun _ => 1) = ![0, 0, 1, 1, 1, 1, 2, 2, 2] i := by
        intro i; fin_cases i <;> simp [powerWeight, radixY, Fin.sum_univ_two]
      obtain ⟨c, hc0, hint, hQ0, hQd, _, hZ⟩ := hDec (ZMod 7) (Fin 9) E hmon 2 2 6 Finset.univ r
        radixX radixY (digitPowers 3 2) (by simp)
        (by
          intro i k hik
          simp only [hpw] at hik
          revert i k
          decide)
        (by intro i; rw [hE2]; fin_cases i <;> simp [radixX])
        (by intro i; rw [hE2, hpw1]; fin_cases i <;> simp [radixX])
        (by intro i; rw [hpw]; fin_cases i <;> simp)
      exact ⟨c, hc0, hint, hQ0, hQd, hZ⟩
  exact ⟨hDec, hRad, hCon, hCol, hCur, hSG⟩
