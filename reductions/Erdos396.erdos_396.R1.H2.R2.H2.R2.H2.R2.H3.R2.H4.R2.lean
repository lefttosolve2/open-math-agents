import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2

/-!
A reduction to smooth blocks and a count of blocks with too few high digits.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2_H4_R2

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k a : ℕ, 5 ≤ k → 2 ≤ a →
    ∃ n : ℕ, k + 1 ≤ n ∧
      (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
      (∀ p i : ℕ, p.Prime → k + 1 < p → i ≤ k → p ∣ n - i →
        p ^ a ≤ n)

def H2 : Prop := by
  classical
  exact ∀ k : ℕ, 5 ≤ k → ∃ a : ℕ, 2 ≤ a ∧
    ∀ t : ℕ, ∃ T : ℕ, t ≤ T ∧
      (let S := (Icc (k + 1) T).filter fun n =>
        (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
        (∀ p i : ℕ, p.Prime → k + 1 < p → i ≤ k → p ∣ n - i →
          p ^ a ≤ n)
       let bad := fun i : ℕ => S.filter fun n =>
        ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ p ∣ n - i ∧
          ((range (Nat.log p n + 1)).filter fun j =>
            p ≤ 2 * (((n - i) / p / p ^ j) % p)).card <
              (n - i).factorization p
       S.Nonempty → (∑ i ∈ range (k + 1), (bad i).card) < S.card)

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H4 := by
  classical
  intro hBlocks hDigits
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2.H4
  intro _ hCut _ _ _ k hk
  unfold H1 at hBlocks
  unfold H2 at hDigits
  obtain ⟨a, ha, hCount⟩ := hDigits k hk
  obtain ⟨t, ht, hModt, hSmootht⟩ := hBlocks k a hk ha
  obtain ⟨T, htT, hCountT⟩ := hCount t
  let S := (Icc (k + 1) T).filter fun n =>
    (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    (∀ p i : ℕ, p.Prime → k + 1 < p → i ≤ k → p ∣ n - i →
      p ^ a ≤ n)
  let bad := fun i : ℕ => S.filter fun n =>
    ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ p ∣ n - i ∧
      ((range (Nat.log p n + 1)).filter fun j =>
        p ≤ 2 * (((n - i) / p / p ^ j) % p)).card <
          (n - i).factorization p
  have htmem : t ∈ S := by
    dsimp only [S]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ht, htT⟩, hModt, hSmootht⟩
  have hsum : (∑ i ∈ range (k + 1), (bad i).card) < S.card :=
    hCountT ⟨t, htmem⟩
  let U := (range (k + 1)).biUnion bad
  have hU : U.card < S.card := by
    calc
      U.card ≤ ∑ i ∈ range (k + 1), (bad i).card := by
        dsimp only [U]
        apply Finset.card_biUnion_le
      _ < S.card := hsum
  have hw : ∃ n ∈ S, n ∉ U := by
    by_contra h
    have hsub : S ⊆ U := by
      intro n hn
      by_contra hnu
      exact h ⟨n, hn, hnu⟩
    exact (not_le_of_gt hU) (Finset.card_le_card hsub)
  obtain ⟨n, hnS, hnU⟩ := hw
  have hnS' := hnS
  dsimp only [S] at hnS'
  obtain ⟨hnI, hMod, _⟩ := Finset.mem_filter.mp hnS'
  have hnk : k + 1 ≤ n := (Finset.mem_Icc.mp hnI).1
  refine ⟨n, hnk, ?_, ?_⟩
  · let F := Nat.factorial (k + 1)
    have hF0 : F ≠ 0 := Nat.factorial_ne_zero _
    have hF : F ∣ n + 1 :=
      (show F ∣ F ^ 2 from ⟨F, by rw [pow_two]⟩).trans hMod
    refine ⟨fun p => F.factorization p, ?_⟩
    intro p hp hpk
    have hpow : p ^ F.factorization p ∣ F :=
      (hp.pow_dvd_iff_le_factorization hF0).mpr le_rfl
    refine ⟨hpow.trans hF, ?_⟩
    have hval (i : ℕ) (hi : i ∈ range (k + 1)) :
        (n - i).factorization p = (i + 1).factorization p := by
      have hi' := Finset.mem_range.mp hi
      have hiF : i + 1 ∣ F := Nat.dvd_factorial (by omega) (by omega)
      have hpF : p ∣ F := Nat.dvd_factorial hp.pos hpk
      have hmul : (i + 1) * p ∣ F ^ 2 := by
        simpa only [pow_two] using Nat.mul_dvd_mul hiF hpF
      obtain ⟨q, hq⟩ := hmul.trans hMod
      have hq0 : q ≠ 0 := by
        intro hzero
        simp [hzero] at hq
      have hpq : 0 < p * q := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hq0)
      have hpq' : p ≤ p * q := Nat.le_of_dvd hpq ⟨q, rfl⟩
      have hp1 := hp.one_lt
      have hq' : p * q - 1 ≠ 0 := by omega
      have hnd : ¬ p ∣ p * q - 1 := by
        intro hd
        have hd' := Nat.dvd_sub (show p ∣ p * q from ⟨q, rfl⟩) hd
        rw [show p * q - (p * q - 1) = 1 by omega] at hd'
        exact (not_le_of_gt hp1) (Nat.le_of_dvd (by decide) hd')
      have he : n - i = (i + 1) * (p * q - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, ← hq]
        omega
      rw [he, Nat.factorization_mul (by omega : i + 1 ≠ 0) hq',
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, Nat.add_zero]
    have hprod : (∏ i ∈ range (k + 1), (n - i)) = F * n.choose (k + 1) := by
      dsimp only [F]
      rw [← Nat.descFactorial_eq_prod_range]
      first
      | exact Nat.descFactorial_eq_factorial_mul_choose _ _
      | simpa only [Nat.mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose n (k + 1))
      | exact (Nat.factorial_mul_choose_eq_descFactorial _ _).symm
      | exact?
    have hfac (m : ℕ) : (∏ i ∈ range m, (i + 1)) = m.factorial := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]
    have hprodVal (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
        (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
        have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx =>
          hf x (Finset.mem_insert_of_mem hx)
        have hps : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
        rw [Finset.prod_insert hi, Finset.sum_insert hi,
          Nat.factorization_mul hfi hps, Finsupp.add_apply, ih hfs]
    have hleft : ∀ i ∈ range (k + 1), n - i ≠ 0 := by
      intro i hi
      have := Finset.mem_range.mp hi
      omega
    have hright : ∀ i ∈ range (k + 1), i + 1 ≠ 0 := by
      intro i _
      omega
    have hc0 : n.choose (k + 1) ≠ 0 := by
      first
      | exact Nat.choose_ne_zero hnk
      | exact Nat.ne_of_gt (Nat.choose_pos hnk)
    change F.factorization p + (n.choose (k + 1)).factorization p ≤ F.factorization p
    apply le_of_eq
    calc
      F.factorization p + (n.choose (k + 1)).factorization p =
          (F * n.choose (k + 1)).factorization p := by
        rw [Nat.factorization_mul hF0 hc0, Finsupp.add_apply]
      _ = ∑ i ∈ range (k + 1), (n - i).factorization p := by
        rw [← hprod]
        exact hprodVal _ _ hleft
      _ = ∑ i ∈ range (k + 1), (i + 1).factorization p :=
        Finset.sum_congr rfl hval
      _ = F.factorization p := by
        rw [← hprodVal _ _ hright, hfac]
  · intro p hp hpk i hi
    by_cases hd : p ∣ n - i
    · let D := (range (Nat.log p n + 1)).filter fun j =>
        p ≤ 2 * (((n - i) / p / p ^ j) % p)
      have hD : (n - i).factorization p ≤ D.card := by
        by_contra h
        apply hnU
        change n ∈ (range (k + 1)).biUnion bad
        apply Finset.mem_biUnion.mpr
        refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [bad]
        exact Finset.mem_filter.mpr ⟨hnS, p, hp, hpk, hd, lt_of_not_ge h⟩
      have hq : n / p = (n - i) / p := by
        have hmul : p * ((n - i) / p) = n - i := by
          rw [Nat.mul_comm, Nat.div_mul_cancel hd]
        have he : i + p * ((n - i) / p) = n := by omega
        calc
          n / p = (i + p * ((n - i) / p)) / p :=
            congrArg (fun x : ℕ => x / p) he.symm
          _ = (n - i) / p := by
            rw [Nat.add_mul_div_left _ _ hp.pos,
              Nat.div_eq_of_lt (show i < p by omega), Nat.zero_add]
      have hcarry (j : ℕ) (hj : p ≤ 2 * (((n - i) / p / p ^ j) % p)) :
          p ^ (j + 2) ≤ 2 * (n % p ^ (j + 2)) := by
        have hqj : n / p ^ (j + 1) = (n - i) / p / p ^ j := by
          rw [pow_succ p j, Nat.mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul, hq]
        let b := p ^ (j + 1)
        have hb : 0 < b := pow_pos hp.pos _
        have hrem :
            n % (b * p) / b + p * (n / b / p) = n / b := by
          calc
            _ = (n % (b * p) + b * (p * (n / b / p))) / b :=
              (Nat.add_mul_div_left _ _ hb).symm
            _ = n / b := by
              rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mod_add_div]
        have hdiv : n % (b * p) / b = (n / b) % p := by
          have he := Nat.mod_add_div (n / b) p
          omega
        have hle : b * ((n / b) % p) ≤ n % (b * p) := by
          rw [← hdiv]
          have he := Nat.mod_add_div (n % (b * p)) b
          omega
        have hj' : p ≤ 2 * ((n / b) % p) := by
          change p ≤ 2 * ((n / p ^ (j + 1)) % p)
          rw [hqj]
          exact hj
        have hpw : p ^ (j + 2) = b * p := pow_succ p (j + 1)
        rw [hpw]
        calc
          b * p ≤ b * (2 * ((n / b) % p)) := Nat.mul_le_mul_left b hj'
          _ = 2 * (b * ((n / b) % p)) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left 2 hle
      let e : ℕ ↪ ℕ := ⟨fun j => j + 2, by
        intro x y h
        exact Nat.add_right_cancel h⟩
      calc
        (n - i).factorization p ≤ D.card := hD
        _ = (D.map e).card := by simp
        _ ≤ _ := by
          apply Finset.card_le_card
          intro l hl
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
          dsimp only [D] at hj
          have hc := hcarry j (Finset.mem_filter.mp hj).2
          have hlo : 1 ≤ j + 2 := by omega
          have hpw := hCut n p (j + 2) hp hlo hc
          have hlog : j + 2 ≤ Nat.log p (2 * n) := by
            first
            | exact Nat.le_log_of_pow_le hp.one_lt hpw
            | exact Nat.le_log_of_pow_le hpw
            | exact?
          have hInterval : j + 2 ∈ Finset.Icc 1 (Nat.log p (2 * n)) :=
            Finset.mem_Icc.mpr ⟨hlo, hlog⟩
          exact Finset.mem_filter.mpr ⟨hInterval, hc⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R2_H4_R2
