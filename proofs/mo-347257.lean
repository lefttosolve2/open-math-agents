import OMAStatements.S_mo_347257

open scoped BigOperators
open OMA.S_mo_347257

private lemma frequency_cons {r t : ℕ} (i : Fin r) (w : Fin t → Fin r) (j : Fin r) :
    frequency (r := r) (t := t + 1) (Fin.cons i w) j =
      (if j = i then 1 else 0) + frequency (r := r) (t := t) w j := by
  simp only [frequency]
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

private lemma update_add_frequency_cons {r t : ℕ} (counts : Fin r → ℕ) (i : Fin r)
    (w : Fin t → Fin r) (j : Fin r) :
    update counts i j + frequency w j =
      counts j + frequency (r := r) (t := t + 1) (Fin.cons i w) j := by
  rw [update, frequency_cons, Nat.add_assoc]

private noncomputable def consProdEquiv {r t : ℕ} :
    (Fin r × (Fin t → Fin r)) ≃ (Fin (t + 1) → Fin r) :=
  Equiv.mk
    (fun p => Fin.cons p.1 p.2)
    (fun word => (word (0 : Fin (t + 1)), fun j : Fin t => word (Fin.succ j)))
    (by
      intro p
      rcases p with ⟨i, w⟩
      simp [Fin.cons_zero, Fin.cons_succ])
    (by
      intro word
      funext k
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j
        simp [Fin.cons_succ])

private lemma sum_card_words_succ {r t : ℕ} (P : (Fin r → ℕ) → Prop)
    [DecidablePred P] (counts : Fin r → ℕ) :
    (∑ i : Fin r,
      (Finset.univ.filter (fun w : Fin t → Fin r =>
        P (fun j => update counts i j + frequency w j))).card)
    = (Finset.univ.filter (fun word : Fin (t + 1) → Fin r =>
        P (fun j => counts j + frequency word j))).card := by
  classical
  calc
    (∑ i : Fin r,
      (Finset.univ.filter (fun w : Fin t → Fin r =>
        P (fun j => update counts i j + frequency w j))).card)
      = ∑ i : Fin r, ∑ w : Fin t → Fin r,
          (if P (fun j => update counts i j + frequency w j) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.card_filter]
    _ = ∑ p : Fin r × (Fin t → Fin r),
          (if P (fun j => update counts p.1 j + frequency p.2 j) then 1 else 0) := by
            rw [Fintype.sum_prod_type]
    _ = ∑ word : Fin (t + 1) → Fin r,
          (if P (fun j => counts j + frequency word j) then 1 else 0) := by
            refine Fintype.sum_equiv (consProdEquiv (r := r) (t := t)) _ _ ?_
            intro p
            rcases p with ⟨i, w⟩
            have hpred : (fun j => update counts i j + frequency w j)
                = (fun j => counts j + frequency (Fin.cons i w) j) := by
              funext j
              exact update_add_frequency_cons counts i w j
            by_cases hp : P (fun j => update counts i j + frequency w j)
            · have hq : P (fun j => counts j + frequency (Fin.cons i w) j) := by
                rw [← hpred]; exact hp
              simp [consProdEquiv, hp, hq]
            · have hq : ¬ P (fun j => counts j + frequency (Fin.cons i w) j) := by
                rw [← hpred]; exact hp
              simp [consProdEquiv, hp, hq]
    _ = (Finset.univ.filter (fun word : Fin (t + 1) → Fin r =>
          P (fun j => counts j + frequency word j))).card := by
            rw [Finset.card_filter]

private lemma successfulWords_eq_card {r k m t : ℕ} (counts : Fin r → ℕ) :
    successfulWords (r := r) k m t counts =
      (Finset.univ.filter (fun word : Fin t → Fin r =>
        reached k m (fun i => counts i + frequency word i))).card := by
  classical
  induction t generalizing counts with
  | zero =>
      have hfreq : ∀ (word : Fin 0 → Fin r) (i : Fin r), frequency word i = 0 := by
        intro word i
        simp [frequency]
      by_cases h : reached k m counts
      · have hpred : (fun word : Fin 0 → Fin r =>
            reached k m (fun i => counts i + frequency word i)) = fun _ => True := by
          funext word
          have hfun : (fun i => counts i + frequency word i) = counts := by
            funext i
            simp [hfreq word i]
          simp [hfun, h]
        simp [successfulWords, h, hpred]
      · have hpred : (fun word : Fin 0 → Fin r =>
            reached k m (fun i => counts i + frequency word i)) = fun _ => False := by
          funext word
          have hfun : (fun i => counts i + frequency word i) = counts := by
            funext i
            simp [hfreq word i]
          simp [hfun, h]
        simp [successfulWords, h, hpred]
  | succ t ih =>
      change (∑ i : Fin r, successfulWords (r := r) k m t (update counts i)) =
        (Finset.univ.filter (fun word : Fin (t + 1) → Fin r =>
          reached k m (fun i => counts i + frequency word i))).card
      calc
        (∑ i : Fin r, successfulWords (r := r) k m t (update counts i))
            = ∑ i : Fin r,
                (Finset.univ.filter (fun word : Fin t → Fin r =>
                  reached k m (fun j => update counts i j + frequency word j))).card := by
              apply Finset.sum_congr rfl
              intro i _
              exact ih (update counts i)
        _ = (Finset.univ.filter (fun word : Fin (t + 1) → Fin r =>
              reached k m (fun j => counts j + frequency word j))).card := by
              exact sum_card_words_succ (P := fun c => reached k m c) counts

theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m t _ _
  have hcount : successfulWords (r := r) k m t (0 : Fin r → ℕ) =
      (Finset.univ.filter (fun word : Fin t → Fin r =>
        reached k m (frequency word))).card := by
    simpa using (successfulWords_eq_card (r := r) (k := k) (m := m) (t := t)
      (counts := (0 : Fin r → ℕ)))
  rw [hcount]
