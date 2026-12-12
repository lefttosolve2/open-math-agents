import OMAStatements.S_mo_209368

open scoped BigOperators
open OMA.S_mo_209368

private lemma card_subtype_ne_two {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    Fintype.card {x : Fin n // x ≠ a ∧ x ≠ b} = n - 2 := by
  have heq : {x : Fin n // x ≠ a ∧ x ≠ b} ≃ ↥((Finset.univ.erase a).erase b) :=
    { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe]
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  omega

private lemma card_perm_two_pts {n : ℕ} (hn : 2 ≤ n) {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) :
    Fintype.card {σ : Equiv.Perm (Fin n) // σ a = c ∧ σ b = d} = Nat.factorial (n - 2) := by
  classical
  let A := {x : Fin n // x ≠ a ∧ x ≠ b}
  let B := {y : Fin n // y ≠ c ∧ y ≠ d}
  have heqv : {σ : Equiv.Perm (Fin n) // σ a = c ∧ σ b = d} ≃ (A ≃ B) :=
    { toFun := fun ⟨σ, hσa, hσb⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨σ x,
            fun heq => hx.1 (σ.injective (heq.trans hσa.symm)),
            fun heq => hx.2 (σ.injective (heq.trans hσb.symm))⟩
          invFun := fun ⟨y, hy⟩ => ⟨σ.symm y,
            fun heq => hy.1 (by rw [← hσa, ← heq, σ.apply_symm_apply]),
            fun heq => hy.2 (by rw [← hσb, ← heq, σ.apply_symm_apply])⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (σ.apply_symm_apply y) }
      invFun := fun φ =>
        ⟨{ toFun := fun x =>
            if hxa : x = a then c
            else if hxb : x = b then d
            else (φ ⟨x, hxa, hxb⟩).1
           invFun := fun y =>
            if hyc : y = c then a
            else if hyd : y = d then b
            else (φ.symm ⟨y, hyc, hyd⟩).1
           left_inv := fun x => by
            by_cases hxa : x = a
            · subst hxa; simp
            · by_cases hxb : x = b
              · subst hxb; simp [hab.symm, hcd.symm]
              · have h1 := (φ ⟨x, hxa, hxb⟩).2.1
                have h2 := (φ ⟨x, hxa, hxb⟩).2.2
                simp only [dif_neg hxa, dif_neg hxb, dif_neg h1, dif_neg h2]
                exact congrArg Subtype.val (φ.left_inv ⟨x, hxa, hxb⟩)
           right_inv := fun y => by
            by_cases hyc : y = c
            · subst hyc; simp
            · by_cases hyd : y = d
              · subst hyd; simp [hcd.symm, hab.symm]
              · have h1 := (φ.symm ⟨y, hyc, hyd⟩).2.1
                have h2 := (φ.symm ⟨y, hyc, hyd⟩).2.2
                simp only [dif_neg hyc, dif_neg hyd, dif_neg h1, dif_neg h2]
                exact congrArg Subtype.val (φ.right_inv ⟨y, hyc, hyd⟩) },
         by simp, by simp [hab.symm]⟩
      left_inv := fun ⟨σ, hσa, hσb⟩ => by
        apply Subtype.ext
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [hσa]
        · by_cases hxb : x = b
          · subst hxb; simp [hσb, hxa]
          · simp [hxa, hxb]
      right_inv := fun φ => by
        ext ⟨x, hx⟩
        simp [hx.1, hx.2] }
  have hcardAB : Fintype.card A = Fintype.card B := by
    rw [card_subtype_ne_two hn a b hab, card_subtype_ne_two hn c d hcd]
  rw [Fintype.card_congr heqv, Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) (Fintype.equivOfCardEq hcardAB).symm)]
  rw [Fintype.card_perm, card_subtype_ne_two hn a b hab]

private lemma card_edges (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val + 1 = p.2.val)).card = n - 1 := by
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val + 1 = p.2.val)
  have hbij : E.card = (Finset.univ : Finset (Fin (n - 1))).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1.val, by
      have := (Finset.mem_filter.mp ‹_›).2
      omega⟩) ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hval
      have hp1 := (Finset.mem_filter.mp hp₁).2
      have hp2 := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.1.val = p₂.1.val := by injection hval
      ext <;> omega
    · intro i _
      refine ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), ?_, by ext; simp⟩
      simp [E]
  rw [hbij, Finset.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n hn _
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [preserved]
  · have hn2' : 2 ≤ n := hn2
    let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val + 1 = p.2.val)
    have hpres : ∀ σ : Equiv.Perm (Fin n),
        preserved σ = ∑ p ∈ E, ∑ q ∈ E,
          ((if σ p.1 = q.1 ∧ σ p.2 = q.2 then 1 else 0) +
           (if σ p.1 = q.2 ∧ σ p.2 = q.1 then 1 else 0)) := by
      intro σ
      unfold preserved
      rw [Finset.card_eq_sum_ones]
      have hsub : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val + 1 = p.2.val ∧
          ((σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val))) =
          E.filter (fun p => (σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val) := by
        ext p; simp [E]
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_edge := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ p.2 := fun heq => by rw [heq] at hp_edge; omega
      by_cases h1 : (σ p.1).val + 1 = (σ p.2).val
      · have h2 : ¬ (σ p.2).val + 1 = (σ p.1).val := by omega
        simp only [Or.inl h1, ↓reduceIte]
        have hq0 : (σ p.1, σ p.2) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have hsum1 : ∑ q ∈ E, (if σ p.1 = q.1 ∧ σ p.2 = q.2 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (σ p.1, σ p.2)]
          · simp
          · intro q _ hq
            have : ¬ (σ p.1 = q.1 ∧ σ p.2 = q.2) := fun ⟨a, b⟩ => hq (Prod.ext a.symm b.symm)
            simp [this]
          · intro hn0; exact False.elim (hn0 hq0)
        have hsum2 : ∑ q ∈ E, (if σ p.1 = q.2 ∧ σ p.2 = q.1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hq_edge := (Finset.mem_filter.mp hq).2
          have hnot : ¬ (σ p.1 = q.2 ∧ σ p.2 = q.1) := by
            rintro ⟨ha, hb⟩
            rw [ha, hb] at h1
            omega
          simp [hnot]
        rw [Finset.sum_add_distrib, hsum1, hsum2]
      · by_cases h2 : (σ p.2).val + 1 = (σ p.1).val
        · simp only [h1, h2, or_true, ↓reduceIte]
          have hq0 : (σ p.2, σ p.1) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hsum1 : ∑ q ∈ E, (if σ p.1 = q.1 ∧ σ p.2 = q.2 then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hq_edge := (Finset.mem_filter.mp hq).2
            have hnot : ¬ (σ p.1 = q.1 ∧ σ p.2 = q.2) := by
              rintro ⟨ha, hb⟩
              rw [ha, hb] at h2
              omega
            simp [hnot]
          have hsum2 : ∑ q ∈ E, (if σ p.1 = q.2 ∧ σ p.2 = q.1 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single (σ p.2, σ p.1)]
            · simp
            · intro q _ hq
              have : ¬ (σ p.1 = q.2 ∧ σ p.2 = q.1) := fun ⟨a, b⟩ => hq (Prod.ext b.symm a.symm)
              simp [this]
            · intro hn0; exact False.elim (hn0 hq0)
          rw [Finset.sum_add_distrib, hsum1, hsum2]
        · simp only [h1, h2, or_self, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun q hq => ?_
          have hq_edge := (Finset.mem_filter.mp hq).2
          have ha : ¬ (σ p.1 = q.1 ∧ σ p.2 = q.2) := by
            rintro ⟨e1, e2⟩; rw [e1, e2] at h1; exact h1 hq_edge
          have hb : ¬ (σ p.1 = q.2 ∧ σ p.2 = q.1) := by
            rintro ⟨e1, e2⟩; rw [e1, e2] at h2; exact h2 hq_edge
          simp [ha, hb]
    simp_rw [hpres]
    rw [Finset.sum_comm]
    trans ∑ p ∈ E, ∑ q ∈ E, (2 * Nat.factorial (n - 2))
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp_edge := (Finset.mem_filter.mp hp).2
      have hq_edge := (Finset.mem_filter.mp hq).2
      have hpne : p.1 ≠ p.2 := fun heq => by rw [heq] at hp_edge; omega
      have hqne : q.1 ≠ q.2 := fun heq => by rw [heq] at hq_edge; omega
      rw [Finset.sum_add_distrib]
      have s1 : (∑ σ : Equiv.Perm (Fin n), if σ p.1 = q.1 ∧ σ p.2 = q.2 then 1 else 0) =
          Nat.factorial (n - 2) := by
        rw [← Finset.card_filter, ← Fintype.card_subtype]
        convert card_perm_two_pts hn2' hpne hqne
      have s2 : (∑ σ : Equiv.Perm (Fin n), if σ p.1 = q.2 ∧ σ p.2 = q.1 then 1 else 0) =
          Nat.factorial (n - 2) := by
        rw [← Finset.card_filter, ← Fintype.card_subtype]
        convert card_perm_two_pts hn2' hpne hqne.symm
      rw [s1, s2]
      ring
    · rw [Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, card_edges n hn]
      have hfac : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
        have hsub : n - 1 = (n - 2) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      calc
        (n - 1) * ((n - 1) * (2 * Nat.factorial (n - 2)))
            = 2 * (n - 1) * ((n - 1) * Nat.factorial (n - 2)) := by ring
        _ = 2 * (n - 1) * Nat.factorial (n - 1) := by rw [← hfac]
