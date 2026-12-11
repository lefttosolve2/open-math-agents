-- Upstream: statements/mo-264553.lean (declaration OMA.S_mo_264553.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_264553
import Mathlib

open OMA.S_mo_264553

lemma mo264553_fs (r : ℕ) : ∀ f : Fin r → ℤ, finSumInt f = ∑ i, f i := by
  induction r with
  | zero => intro f; simp [finSumInt]
  | succ n ih => intro f; rw [finSumInt, ih, Fin.sum_univ_succ]

lemma mo264553_inter (r : ℕ) (D E : Pic r) : inter r D E = D.1 * E.1 - ∑ i, D.2 i * E.2 i := by
  unfold inter; rw [mo264553_fs]

lemma mo264553_p1a : inter 5 (antiK 5) (antiK 5) = 4 ∧
     (∀ i : Fin 4, inter 5 (root4A1 i) (root4A1 i) = -2 ∧
                   inter 5 (antiK 5) (root4A1 i) = 0) ∧
     (∀ i j : Fin 4, i ≠ j → inter 5 (root4A1 i) (root4A1 j) = 0) ∧
     (inter 5 (antiK 5) counterDiv = 0 ∧ inter 5 counterDiv counterDiv = -2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

lemma mo264553_ext {r : ℕ} (D D' : Pic r) (h1 : D.1 = D'.1) (h2 : ∀ i, D.2 i = D'.2 i) : D = D' :=
  Prod.ext h1 (funext h2)

lemma mo264553_cone : ∀ k : ℕ, In4A1Cone (picScale ((2 * k : ℕ) : ℤ) counterDiv) := by
  intro k
  refine ⟨k, k, k, k, ?_⟩
  apply mo264553_ext
  · simp [picAdd, picScale, root4A1, counterDiv]; ring
  · intro i
    fin_cases i <;> simp [picAdd, picScale, root4A1, counterDiv, vec5] <;> ring

lemma mo264553_span : ∀ k : ℕ, ¬ In4A1Span (picScale ((2 * k + 1 : ℕ) : ℤ) counterDiv) := by
  rintro k ⟨a0, a1, a2, a3, h⟩
  have h0 := congrFun (congrArg Prod.snd h) 0
  have h1 := congrFun (congrArg Prod.snd h) 1
  simp [picAdd, picScale, root4A1, counterDiv, vec5] at h0 h1
  omega

lemma mo264553_neg : ∀ C : Pic 5, inter 5 (antiK 5) C = 0 → C ≠ picZero 5 →
       inter 5 C C ≤ -2 ∧ ∃ t : ℤ, inter 5 C C = 2 * t := by
  rintro ⟨c0, f⟩ hK hC
  simp only [mo264553_inter, antiK, Fin.sum_univ_five] at hK ⊢
  have e0 := Int.even_mul_pred_self (f 0)
  have e1 := Int.even_mul_pred_self (f 1)
  have e2 := Int.even_mul_pred_self (f 2)
  have e3 := Int.even_mul_pred_self (f 3)
  have e4 := Int.even_mul_pred_self (f 4)
  have ec := Int.even_mul_pred_self c0
  obtain ⟨q0, hq0⟩ := e0
  obtain ⟨q1, hq1⟩ := e1
  obtain ⟨q2, hq2⟩ := e2
  obtain ⟨q3, hq3⟩ := e3
  obtain ⟨q4, hq4⟩ := e4
  obtain ⟨qc, hqc⟩ := ec
  have hK' : f 0 + f 1 + f 2 + f 3 + f 4 = -(3 * c0) := by linarith
  have hs : (f 0 + f 1 + f 2 + f 3 + f 4) ^ 2 = 9 * (c0 * c0) := by rw [hK']; ring
  have hev : c0 * c0 - (f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4) = 2 * (2 * c0 + qc - (q0 + q1 + q2 + q3 + q4)) := by
    linarith [hq0, hq1, hq2, hq3, hq4, hqc, hK']
  have cs : 9 * (c0 * c0) ≤ 5 * (f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4) := by
    linarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 0 - f 2), sq_nonneg (f 0 - f 3), sq_nonneg (f 0 - f 4),
      sq_nonneg (f 1 - f 2), sq_nonneg (f 1 - f 3), sq_nonneg (f 1 - f 4), sq_nonneg (f 2 - f 3),
      sq_nonneg (f 2 - f 4), sq_nonneg (f 3 - f 4), hs]
  have n0 := mul_self_nonneg c0
  have n1 := mul_self_nonneg (f 0)
  have n2 := mul_self_nonneg (f 1)
  have n3 := mul_self_nonneg (f 2)
  have n4 := mul_self_nonneg (f 3)
  have n5 := mul_self_nonneg (f 4)
  have hle : c0 * c0 - (f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4) ≤ 0 := by linarith
  have hne : c0 * c0 - (f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4) ≠ 0 := by
    intro hz
    have hc0 : c0 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) n0)
    subst hc0
    have z0 : f 0 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) n1)
    have z1 : f 1 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) n2)
    have z2 : f 2 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) n3)
    have z3 : f 3 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) n4)
    have z4 : f 4 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) n5)
    apply hC
    apply mo264553_ext
    · rfl
    · intro i
      fin_cases i <;> simp [picZero, z0, z1, z2, z3, z4]
  exact ⟨by omega, _, hev⟩

lemma mo264553_nonsat : InNonSatMonoid (0, 2) ∧ ¬ InNonSatMonoid (0, 1) := by
  refine ⟨⟨1, 1, by simp, by simp⟩, ?_⟩
  rintro ⟨a, b, h1, h2⟩
  simp at h1 h2
  omega

lemma mo264553_rr : ∀ (r : ℕ) (D : Pic r),
      (∃ t : ℤ, inter r D D + inter r (antiK r) D = 2 * t) ∧
      (0 ≤ inter r D D → 0 ≤ inter r (antiK r) D →
        1 ≤ 1 + (inter r D D + inter r (antiK r) D) / 2) := by
  intro r D
  refine ⟨?_, fun h1 h2 => ?_⟩
  · have key : inter r D D + inter r (antiK r) D = D.1 * (D.1 + 3) - ∑ i, D.2 i * (D.2 i - 1) := by
      simp only [mo264553_inter, antiK]
      have a1 : ∑ i, D.2 i * (D.2 i - 1) = ∑ i, D.2 i * D.2 i - ∑ i, D.2 i := by
        simp [mul_sub, Finset.sum_sub_distrib]
      have a2 : ∑ i, (-1 : ℤ) * D.2 i = - ∑ i, D.2 i := by simp
      rw [a1, a2]; ring
    have hE1 : Even (D.1 * (D.1 + 3)) := by
      have := Int.even_mul_succ_self D.1
      have h2 : D.1 * (D.1 + 3) = D.1 * (D.1 + 1) + 2 * D.1 := by ring
      rw [h2]; exact this.add (even_two_mul _)
    have hE2 : Even (∑ i, D.2 i * (D.2 i - 1)) :=
      Finset.even_sum _ (fun i _ => Int.even_mul_pred_self _)
    obtain ⟨s, hs⟩ := hE1.sub hE2
    exact ⟨s, by rw [key, hs]; ring⟩
  · have : 0 ≤ (inter r D D + inter r (antiK r) D) / 2 := Int.ediv_nonneg (by linarith) (by norm_num)
    linarith

lemma mo264553_sat1 : ∀ (d : ℤ) (n : ℕ), 0 < n → 0 ≤ (n : ℤ) * d → 0 ≤ d := by
  intro d n hn h
  by_contra hd
  have := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn : (0 : ℤ) < n) (lt_of_not_ge hd)
  linarith

lemma mo264553_sat2 : ∀ (D : ℤ × ℤ) (n : ℕ), 0 < n → IsEffP1P1 ((n : ℤ) * D.1, (n : ℤ) * D.2) → IsEffP1P1 D := by
  intro D n hn h
  unfold IsEffP1P1 at h ⊢
  exact ⟨mo264553_sat1 _ n hn h.1, mo264553_sat1 _ n hn h.2⟩

lemma mo264553_sat3 : ∀ (D : Pic 1) (n : ℕ), 0 < n → IsEffF1 (picScale (n : ℤ) D) → IsEffF1 D := by
  intro D n hn h
  obtain ⟨a, b, h⟩ := h
  have h1 := congrArg Prod.fst h
  have h2 := congrFun (congrArg Prod.snd h) 0
  simp [picAdd, picScale] at h1 h2
  have hn' : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  have hb : 0 ≤ D.1 := mo264553_sat1 _ n hn (by rw [h1]; positivity)
  have ha : 0 ≤ D.2 0 + D.1 := mo264553_sat1 _ n hn (by nlinarith)
  refine ⟨(D.2 0 + D.1).toNat, D.1.toNat, ?_⟩
  apply mo264553_ext
  · simp [picAdd, picScale]; omega
  · intro i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [picAdd, picScale]; omega

lemma mo264553_iSub (r : ℕ) (D E F : Pic r) : inter r (picSub D E) F = inter r D F - inter r E F := by
  simp only [mo264553_inter, picSub, sub_mul, Finset.sum_sub_distrib]; ring

lemma mo264553_iAdd (r : ℕ) (D E F : Pic r) : inter r (picAdd D E) F = inter r D F + inter r E F := by
  simp only [mo264553_inter, picAdd, add_mul, Finset.sum_add_distrib]; ring

lemma mo264553_iScale (r : ℕ) (n : ℤ) (D F : Pic r) : inter r (picScale n D) F = n * inter r D F := by
  simp only [mo264553_inter, picScale, mul_assoc, ← Finset.mul_sum]; ring

lemma mo264553_iScale' (r : ℕ) (n : ℤ) (D F : Pic r) : inter r F (picScale n D) = n * inter r F D := by
  have : ∀ i, F.2 i * (n * D.2 i) = n * (F.2 i * D.2 i) := fun i => by ring
  simp only [mo264553_inter, picScale, this, ← Finset.mul_sum]; ring

lemma mo264553_peel (r : ℕ) (IsEff : Pic r → Prop) (E : Pic r)
    (hE : inter r E E = -1)
    (hp : ∀ D : Pic r, IsEff D → inter r D E < 0 → IsEff (picSub D E)) :
    ∀ t : ℕ, ∀ X : Pic r, IsEff X → inter r X E = -(t : ℤ) → IsEff (picSub X (picScale (t : ℤ) E)) := by
  intro t
  induction t with
  | zero =>
    intro X hX _
    have : picSub X (picScale ((0 : ℕ) : ℤ) E) = X := by
      apply mo264553_ext <;> simp [picSub, picScale]
    rw [this]; exact hX
  | succ t ih =>
    intro X hX hXE
    have hneg : inter r X E < 0 := by rw [hXE]; push_cast; omega
    have h1 := hp X hX hneg
    have h2 := ih (picSub X E) h1 (by rw [mo264553_iSub, hE, hXE]; push_cast; ring)
    have : picSub (picSub X E) (picScale (t : ℤ) E) = picSub X (picScale ((t + 1 : ℕ) : ℤ) E) := by
      apply mo264553_ext
      · simp [picSub, picScale]; ring
      · intro i; simp [picSub, picScale]; ring
    rw [this] at h2; exact h2

lemma mo264553_smulEff (r : ℕ) (IsEff : Pic r → Prop)
    (hadd : ∀ D1 D2 : Pic r, IsEff D1 → IsEff D2 → IsEff (picAdd D1 D2)) (E : Pic r) (hE : IsEff E) :
    ∀ m : ℕ, 0 < m → IsEff (picScale (m : ℤ) E) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : picScale ((0 + 1 : ℕ) : ℤ) E = E := by
        apply mo264553_ext <;> simp [picScale]
      rw [this]; exact hE
    · have := hadd _ _ (ih hpos) hE
      have e : picAdd (picScale (m : ℤ) E) E = picScale ((m + 1 : ℕ) : ℤ) E := by
        apply mo264553_ext
        · simp [picAdd, picScale]; ring
        · intro i; simp [picAdd, picScale]; ring
      rw [e] at this; exact this

lemma mo264553_main : ∀ (r : ℕ) (IsEff : Pic r → Prop) (minusOnes : List (Pic r)),
          (∀ (D1 D2 : Pic r), IsEff D1 → IsEff D2 → IsEff (picAdd D1 D2)) →
            (∀ (D : Pic r), IsEff D → 0 ≤ inter r (antiK r) D) →
              (∀ E ∈ minusOnes, IsEff E ∧ inter r E E = -1 ∧ inter r (antiK r) E = 1) →
                (∀ (D E : Pic r), IsEff D → E ∈ minusOnes → inter r D E < 0 → IsEff (picSub D E)) →
                  (∀ (D : Pic r),
                      (∀ E ∈ minusOnes, 0 ≤ inter r D E) → (∃ n : ℕ, 0 < n ∧ IsEff (picScale (n : ℤ) D)) → IsEff D) →
                    ∀ (D : Pic r) (n : ℕ), 0 < n → IsEff (picScale (n : ℤ) D) → IsEff D := by
  intro r IsEff mo hadd hK hmo hpeel hsat
  have main : ∀ N : ℕ, ∀ (D : Pic r) (n : ℕ), 0 < n → IsEff (picScale (n : ℤ) D) →
      (inter r (antiK r) D).toNat = N → IsEff D := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro D n hn hD hN
      have hKD : 0 ≤ inter r (antiK r) D := by
        have := hK _ hD
        rw [mo264553_iScale'] at this
        exact mo264553_sat1 _ n hn this
      by_cases hex : ∃ E ∈ mo, inter r D E < 0
      · obtain ⟨E, hEm, hneg⟩ := hex
        obtain ⟨hEeff, hEE, hKE⟩ := hmo E hEm
        have hEE' : inter r E E = -1 := hEE
        set m : ℕ := (-(inter r D E)).toNat with hm
        have hmz : (m : ℤ) = -(inter r D E) := by rw [hm]; omega
        have hmpos : 0 < m := by omega
        let D' : Pic r := picAdd D (picScale (inter r D E) E)
        have hnm : inter r (picScale (n : ℤ) D) E = -((n * m : ℕ) : ℤ) := by
          rw [mo264553_iScale]; push_cast; rw [hmz]; ring
        have hpe := mo264553_peel r IsEff E hEE' (fun X hX hl => hpeel X E hX hEm hl) (n * m) _ hD hnm
        have hD'eff : IsEff (picScale (n : ℤ) D') := by
          have : picSub (picScale (n : ℤ) D) (picScale ((n * m : ℕ) : ℤ) E) = picScale (n : ℤ) D' := by
            apply mo264553_ext
            · simp [picSub, picScale, D', picAdd]; rw [hmz]; ring
            · intro i; simp [picSub, picScale, D', picAdd]; rw [hmz]; ring
          rw [← this]; exact hpe
        have hKD' : inter r (antiK r) D' = inter r (antiK r) D + inter r D E := by
          show inter r (antiK r) (picAdd D (picScale (inter r D E) E)) = _
          have h1 : ∀ A B C : Pic r, inter r A (picAdd B C) = inter r A B + inter r A C := by
            intro A B C; simp only [mo264553_inter, picAdd, mul_add, Finset.sum_add_distrib]; ring
          rw [h1, mo264553_iScale', hKE]; ring
        have hlt : (inter r (antiK r) D').toNat < N := by
          have := hK _ hD'eff
          rw [mo264553_iScale'] at this
          have hk := mo264553_sat1 _ n hn this
          omega
        have hIH := ih _ hlt D' n hn hD'eff rfl
        have := hadd _ _ hIH (mo264553_smulEff r IsEff hadd E hEeff m hmpos)
        have e : picAdd D' (picScale (m : ℤ) E) = D := by
          apply mo264553_ext
          · simp [picAdd, picScale, D']; rw [hmz]; ring
          · intro i; simp [picAdd, picScale, D']; rw [hmz]; ring
        rw [e] at this; exact this
      · exact hsat D (fun E hE => not_lt.mp (fun h => hex ⟨E, hE, h⟩)) ⟨n, hn, hD⟩
  intro D n hn hD
  exact main _ D n hn hD rfl

theorem OMA.solution : type_of% @OMA.S_mo_264553.main := by
  exact ⟨⟨mo264553_p1a.1, mo264553_p1a.2.1, mo264553_p1a.2.2.1, mo264553_p1a.2.2.2, mo264553_cone, mo264553_span, mo264553_neg⟩, mo264553_nonsat, mo264553_rr, mo264553_sat1, mo264553_sat2, mo264553_sat3, mo264553_main⟩
