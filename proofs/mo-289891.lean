import OMAStatements.S_mo_289891

namespace OMA.P_mo_289891

open OMA.S_mo_289891

private lemma bumpIdx_comm {n : ℕ} (i j : Fin n) (e : Fin n → ℕ) :
    bumpIdx i (bumpIdx j e) = bumpIdx j (bumpIdx i e) := by
  funext k
  unfold bumpIdx
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2] <;> split <;> omega

private lemma bumpIdx_inj {n : ℕ} (k : Fin n) {e1 e2 : Fin n → ℕ}
    (h : bumpIdx k e1 = bumpIdx k e2) : e1 = e2 := by
  funext j
  have hj := congrFun h j
  unfold bumpIdx at hj
  by_cases hjk : j = k
  · subst hjk
    simp at hj
    exact hj
  · simp [hjk] at hj
    exact hj

private lemma dQ_dP_comm {n : ℕ} (i j : Fin n) (H : FPS n) :
    dQ i (dP j H) = dP j (dQ i H) := by
  funext eq ep
  unfold dQ dP
  ring

private lemma dQ_dQ_comm {n : ℕ} (i j : Fin n) (H : FPS n) :
    dQ i (dQ j H) = dQ j (dQ i H) := by
  funext eq ep
  unfold dQ
  rw [bumpIdx_comm i j eq]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : bumpIdx i eq j = eq j := by unfold bumpIdx; simp [Ne.symm hij]
    have h2 : bumpIdx j eq i = eq i := by unfold bumpIdx; simp [hij]
    rw [h1, h2]
    ring

private lemma dP_dP_comm {n : ℕ} (i j : Fin n) (H : FPS n) :
    dP i (dP j H) = dP j (dP i H) := by
  funext eq ep
  unfold dP
  rw [bumpIdx_comm i j ep]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : bumpIdx i ep j = ep j := by unfold bumpIdx; simp [Ne.symm hij]
    have h2 : bumpIdx j ep i = ep i := by unfold bumpIdx; simp [hij]
    rw [h1, h2]
    ring

private lemma finSumQ_zero : ∀ (n : ℕ) (f : Fin n → ℚ),
    (∀ i, f i = 0) → finSumQ n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      unfold finSumQ
      rw [hf 0, finSumQ_zero n (fun i => f i.succ) (fun i => hf i.succ)]
      ring

private lemma divVF_of_symplectic {n : ℕ} (A B : Fin n → FPS n)
    (hsymp : isSymplecticClosed A B) (eq ep : Fin n → ℕ) :
    divVF A B eq ep = 0 := by
  unfold divVF
  apply finSumQ_zero
  intro i
  exact hsymp.2.2 i i eq ep

private lemma hamVF_symplectic {n : ℕ} (H : FPS n) :
    isSymplecticClosed (hamVF H).1 (hamVF H).2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    funext eq ep
    unfold hamVF dQ
    have hcomm := congrFun (congrFun (dQ_dQ_comm j i H) eq) ep
    unfold dQ at hcomm
    calc ((eq j + 1 : ℕ) : ℚ) * -(((bumpIdx j eq i + 1 : ℕ) : ℚ) * H (bumpIdx i (bumpIdx j eq)) ep)
        = -(((eq j + 1 : ℕ) : ℚ) * (((bumpIdx j eq i + 1 : ℕ) : ℚ) * H (bumpIdx i (bumpIdx j eq)) ep)) := by ring
      _ = -(((eq i + 1 : ℕ) : ℚ) * (((bumpIdx i eq j + 1 : ℕ) : ℚ) * H (bumpIdx j (bumpIdx i eq)) ep)) := by rw [hcomm]
      _ = ((eq i + 1 : ℕ) : ℚ) * -(((bumpIdx i eq j + 1 : ℕ) : ℚ) * H (bumpIdx j (bumpIdx i eq)) ep) := by ring
  · intro i j
    unfold hamVF
    exact dP_dP_comm j i H
  · intro i j eq ep
    unfold hamVF
    have hcomm := congrFun (congrFun (dQ_dP_comm j i H) eq) ep
    unfold dQ dP at hcomm ⊢
    calc ((eq j + 1 : ℕ) : ℚ) * (((ep i + 1 : ℕ) : ℚ) * H (bumpIdx j eq) (bumpIdx i ep)) +
          ((ep i + 1 : ℕ) : ℚ) * -(((eq j + 1 : ℕ) : ℚ) * H (bumpIdx j eq) (bumpIdx i ep))
        = 0 := by ring

private lemma part1_proof :
    (∀ (n : ℕ) (H : FPS n),
      (∀ i j : Fin n, dQ i (dP j H) = dP j (dQ i H)) ∧
      (∀ i j : Fin n, dQ i (dQ j H) = dQ j (dQ i H)) ∧
      (∀ i j : Fin n, dP i (dP j H) = dP j (dP i H)) ∧
      isSymplecticClosed (hamVF H).1 (hamVF H).2 ∧
      (∀ eq ep, divVF (hamVF H).1 (hamVF H).2 eq ep = 0)) ∧
    (∀ (n : ℕ) (A B : Fin n → FPS n),
      isSymplecticClosed A B → ∀ eq ep, divVF A B eq ep = 0) := by
  constructor
  · intro n H
    refine ⟨fun i j => dQ_dP_comm i j H, fun i j => dQ_dQ_comm i j H,
      fun i j => dP_dP_comm i j H, hamVF_symplectic H,
      divVF_of_symplectic _ _ (hamVF_symplectic H)⟩
  · intro n A B hsymp eq ep
    exact divVF_of_symplectic A B hsymp eq ep

private def integrateHam1 (A B : Fin 1 → FPS 1) : FPS 1 :=
  fun eq ep =>
    match ep 0 with
    | 0 =>
      match eq 0 with
      | 0 => 0
      | a + 1 => -(((a + 1 : ℕ) : ℚ)⁻¹) * B 0 (fun _ => a) (fun _ => 0)
    | b + 1 => (((b + 1 : ℕ) : ℚ)⁻¹) * A 0 eq (fun _ => b)

private lemma fin1_eq_zero (i : Fin 1) : i = 0 :=
  Fin.ext (by omega)

private lemma fin1_eq_const (e : Fin 1 → ℕ) : e = fun _ => e 0 := by
  funext i
  rw [fin1_eq_zero i]

private lemma part2_proof :
    ∀ (A B : Fin 1 → FPS 1),
      ((∀ eq ep, divVF A B eq ep = 0) ↔ isSymplecticClosed A B) ∧
      ((∀ eq ep, divVF A B eq ep = 0) ↔ ∃ H : FPS 1, hamVF H = (A, B)) := by
  intro A B
  have hdiv_iff : (∀ eq ep, divVF A B eq ep = 0) ↔
      (∀ eq ep, dQ 0 (A 0) eq ep + dP 0 (B 0) eq ep = 0) := by
    constructor <;> intro h eq ep
    · have h0 := h eq ep
      unfold divVF finSumQ finSumQ at h0
      calc dQ 0 (A 0) eq ep + dP 0 (B 0) eq ep
          = dQ 0 (A 0) eq ep + dP 0 (B 0) eq ep + 0 := by ring
        _ = 0 := h0
    · unfold divVF finSumQ finSumQ
      dsimp only
      rw [h eq ep]; ring
  constructor
  · constructor
    · intro hdiv
      have h0 := hdiv_iff.mp hdiv
      refine ⟨?_, ?_, ?_⟩
      · intro i j; rw [fin1_eq_zero i, fin1_eq_zero j]
      · intro i j; rw [fin1_eq_zero i, fin1_eq_zero j]
      · intro i j eq ep; rw [fin1_eq_zero i, fin1_eq_zero j]; exact h0 eq ep
    · intro hsymp eq ep
      exact divVF_of_symplectic A B hsymp eq ep
  · constructor
    · intro hdiv
      have h0 := hdiv_iff.mp hdiv
      refine ⟨integrateHam1 A B, ?_⟩
      apply Prod.ext
      · funext i eq ep
        rw [fin1_eq_zero i]
        unfold hamVF dP integrateHam1
        dsimp only
        have hbp : bumpIdx 0 ep 0 = ep 0 + 1 := by unfold bumpIdx; simp
        rw [hbp]
        dsimp only
        have hne : ((ep 0 + 1 : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (ep 0))
        have hinv : ((ep 0 + 1 : ℕ) : ℚ) * ((ep 0 + 1 : ℕ) : ℚ)⁻¹ = 1 :=
          mul_inv_cancel₀ hne
        have hep : (fun _ : Fin 1 => ep 0) = ep := (fin1_eq_const ep).symm
        rw [hep]
        calc ((ep 0 + 1 : ℕ) : ℚ) * (((ep 0 + 1 : ℕ) : ℚ)⁻¹ * A 0 eq ep)
            = (((ep 0 + 1 : ℕ) : ℚ) * ((ep 0 + 1 : ℕ) : ℚ)⁻¹) * A 0 eq ep := by ring
          _ = 1 * A 0 eq ep := by rw [hinv]
          _ = A 0 eq ep := by ring
      · funext i eq ep
        rw [fin1_eq_zero i]
        unfold hamVF dQ integrateHam1
        dsimp only
        cases hb : ep 0 with
        | zero =>
          have hbq : bumpIdx 0 eq 0 = eq 0 + 1 := by unfold bumpIdx; simp
          rw [hbq]
          dsimp only
          have hne : ((eq 0 + 1 : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (eq 0))
          have hinv : ((eq 0 + 1 : ℕ) : ℚ) * ((eq 0 + 1 : ℕ) : ℚ)⁻¹ = 1 :=
            mul_inv_cancel₀ hne
          have heq1 : (fun _ : Fin 1 => eq 0) = eq := (fin1_eq_const eq).symm
          have hep1 : (fun _ : Fin 1 => (0 : ℕ)) = ep := by
            funext j; rw [fin1_eq_zero j, hb]
          rw [heq1, hep1]
          calc -(((eq 0 + 1 : ℕ) : ℚ) * (-((eq 0 + 1 : ℕ) : ℚ)⁻¹ * B 0 eq ep))
              = (((eq 0 + 1 : ℕ) : ℚ) * ((eq 0 + 1 : ℕ) : ℚ)⁻¹) * B 0 eq ep := by ring
            _ = 1 * B 0 eq ep := by rw [hinv]
            _ = B 0 eq ep := by ring
        | succ b =>
          dsimp only
          have hd := h0 eq (fun _ => b)
          unfold dQ dP at hd
          have hbp : bumpIdx 0 (fun _ : Fin 1 => b) = ep := by
            funext j
            rw [fin1_eq_zero j, hb]
            unfold bumpIdx
            simp
          rw [hbp] at hd
          have hne : ((b + 1 : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
          have hinv : ((b + 1 : ℕ) : ℚ)⁻¹ * ((b + 1 : ℕ) : ℚ) = 1 :=
            inv_mul_cancel₀ hne
          have hneg : ((eq 0 + 1 : ℕ) : ℚ) * A 0 (bumpIdx 0 eq) (fun _ => b) =
              -(((b + 1 : ℕ) : ℚ) * B 0 eq ep) := by
            calc ((eq 0 + 1 : ℕ) : ℚ) * A 0 (bumpIdx 0 eq) (fun _ => b)
                = (((eq 0 + 1 : ℕ) : ℚ) * A 0 (bumpIdx 0 eq) (fun _ => b) +
                    ((b + 1 : ℕ) : ℚ) * B 0 eq ep) - ((b + 1 : ℕ) : ℚ) * B 0 eq ep := by ring
              _ = 0 - ((b + 1 : ℕ) : ℚ) * B 0 eq ep := by rw [hd]
              _ = -(((b + 1 : ℕ) : ℚ) * B 0 eq ep) := by ring
          calc -(((eq 0 + 1 : ℕ) : ℚ) * (((b + 1 : ℕ) : ℚ)⁻¹ * A 0 (bumpIdx 0 eq) (fun _ => b)))
              = -(((b + 1 : ℕ) : ℚ)⁻¹ * (((eq 0 + 1 : ℕ) : ℚ) * A 0 (bumpIdx 0 eq) (fun _ => b))) := by ring
            _ = -(((b + 1 : ℕ) : ℚ)⁻¹ * -(((b + 1 : ℕ) : ℚ) * B 0 eq ep)) := by rw [hneg]
            _ = (((b + 1 : ℕ) : ℚ)⁻¹ * ((b + 1 : ℕ) : ℚ)) * B 0 eq ep := by ring
            _ = 1 * B 0 eq ep := by rw [hinv]
            _ = B 0 eq ep := by ring
    · rintro ⟨H, hH⟩ eq ep
      have hA : A = (hamVF H).1 := (congrArg Prod.fst hH).symm
      have hB : B = (hamVF H).2 := (congrArg Prod.snd hH).symm
      rw [hA, hB]
      exact divVF_of_symplectic _ _ (hamVF_symplectic H) eq ep

private lemma dQ_varQ_eval {n : ℕ} (k : Fin n) (eq ep : Fin n → ℕ) :
    dQ k (varQ k) eq ep =
      @ite ℚ (eq = (fun _ => 0) ∧ ep = (fun _ => 0)) (Classical.propDecidable _) 1 0 := by
  unfold dQ varQ
  by_cases h : eq = (fun _ => 0) ∧ ep = (fun _ => 0)
  · rcases h with ⟨heq, hep⟩
    subst heq; subst hep
    simp
  · have hne : ¬ (bumpIdx k eq = bumpIdx k (fun _ => 0) ∧ ep = (fun _ => 0)) := by
      intro ⟨h1, h2⟩
      exact h ⟨bumpIdx_inj k h1, h2⟩
    simp [h, hne]

private lemma part3_proof :
    ∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ eq ep, divVF (counterVF n hn).1 (counterVF n hn).2 eq ep = 0) ∧
      ¬ isSymplecticClosed (counterVF n hn).1 (counterVF n hn).2 ∧
      ∀ H : FPS n, hamVF H ≠ counterVF n hn := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnotSymp : ¬ isSymplecticClosed (counterVF (m + 2) hn).1 (counterVF (m + 2) hn).2 := by
    intro hsymp
    have h00 := hsymp.2.2 ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => 0) (fun _ => 0)
    unfold counterVF at h00
    dsimp only at h00
    simp only [↓reduceIte] at h00
    have hdq : dQ (⟨0, by omega⟩ : Fin (m + 2)) (varQ ⟨0, by omega⟩) (fun _ => 0) (fun _ => 0) = 1 := by
      rw [dQ_varQ_eval]
      simp
    have hdp : dP (⟨0, by omega⟩ : Fin (m + 2)) (fun _ _ => (0 : ℚ)) (fun _ => 0) (fun _ => 0) = 0 := by
      unfold dP; ring
    rw [hdq, hdp] at h00
    have h10 : (1 : ℚ) = 0 := by
      calc (1 : ℚ) = 1 + 0 := by ring
        _ = 0 := h00
    exact absurd h10 (by decide)
  refine ⟨?_, hnotSymp, ?_⟩
  · intro eq ep
    unfold divVF
    change (dQ (0 : Fin (m + 2)) ((counterVF (m + 2) hn).1 0) eq ep +
            dP (0 : Fin (m + 2)) ((counterVF (m + 2) hn).2 0) eq ep) +
           ((dQ (1 : Fin (m + 2)) ((counterVF (m + 2) hn).1 1) eq ep +
             dP (1 : Fin (m + 2)) ((counterVF (m + 2) hn).2 1) eq ep) +
            finSumQ m (fun i =>
              dQ i.succ.succ ((counterVF (m + 2) hn).1 i.succ.succ) eq ep +
              dP i.succ.succ ((counterVF (m + 2) hn).2 i.succ.succ) eq ep)) = 0
    have htail : finSumQ m (fun i =>
        dQ i.succ.succ ((counterVF (m + 2) hn).1 i.succ.succ) eq ep +
        dP i.succ.succ ((counterVF (m + 2) hn).2 i.succ.succ) eq ep) = 0 := by
      apply finSumQ_zero
      intro i
      unfold counterVF
      dsimp only
      have hne0 : i.succ.succ ≠ (⟨0, by omega⟩ : Fin (m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hne1 : i.succ.succ ≠ (⟨1, by omega⟩ : Fin (m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [hne0, hne1, ↓reduceIte]
      unfold dQ dP
      ring
    rw [htail]
    have ht0 : dQ (0 : Fin (m + 2)) ((counterVF (m + 2) hn).1 0) eq ep +
        dP (0 : Fin (m + 2)) ((counterVF (m + 2) hn).2 0) eq ep =
        @ite ℚ (eq = (fun _ => 0) ∧ ep = (fun _ => 0)) (Classical.propDecidable _) 1 0 := by
      unfold counterVF
      dsimp only
      have h0eq : (0 : Fin (m + 2)) = (⟨0, by omega⟩ : Fin (m + 2)) := rfl
      simp only [h0eq, ↓reduceIte]
      have hdp : dP (⟨0, by omega⟩ : Fin (m + 2)) (fun _ _ => (0 : ℚ)) eq ep = 0 := by
        unfold dP; ring
      rw [hdp, dQ_varQ_eval]
      ring
    have ht1 : dQ (1 : Fin (m + 2)) ((counterVF (m + 2) hn).1 1) eq ep +
        dP (1 : Fin (m + 2)) ((counterVF (m + 2) hn).2 1) eq ep =
        -(@ite ℚ (eq = (fun _ => 0) ∧ ep = (fun _ => 0)) (Classical.propDecidable _) 1 0) := by
      unfold counterVF
      dsimp only
      have h1eq : (1 : Fin (m + 2)) = (⟨1, by omega⟩ : Fin (m + 2)) := by
        apply Fin.ext; simp
      have h1ne0 : (⟨1, by omega⟩ : Fin (m + 2)) ≠ (⟨0, by omega⟩ : Fin (m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [h1eq]
      simp only [h1ne0, ↓reduceIte]
      have hdp : dP (⟨1, by omega⟩ : Fin (m + 2)) (fun _ _ => (0 : ℚ)) eq ep = 0 := by
        unfold dP; ring
      have hdq : dQ (⟨1, by omega⟩ : Fin (m + 2)) (fun eq' ep' => -(varQ ⟨1, by omega⟩ eq' ep')) eq ep =
          -(dQ (⟨1, by omega⟩ : Fin (m + 2)) (varQ ⟨1, by omega⟩) eq ep) := by
        unfold dQ; ring
      rw [hdp, hdq, dQ_varQ_eval]
      ring
    rw [ht0, ht1]
    ring
  · intro H hH
    apply hnotSymp
    rw [← hH]
    exact hamVF_symplectic H

private lemma part4_proof :
    ∀ (L : ℚ) (H : ℚ → ℚ → ℚ),
      L ≠ 0 →
      (∀ q p, H (q + L) p = H q p) →
      ¬ (∀ q h p, H (q + h) p - H q p = -h) := by
  intro L H hL hper hderiv
  have h1 : H (0 + L) 0 = H 0 0 := hper 0 0
  have h2 : H (0 + L) 0 - H 0 0 = -L := hderiv 0 L 0
  rw [h1] at h2
  have hL0 : L = 0 := by
    calc L = -(-L) := by ring
      _ = -(H 0 0 - H 0 0) := by rw [← h2]
      _ = 0 := by ring
  exact hL hL0

end OMA.P_mo_289891

theorem OMA.solution : type_of% @OMA.S_mo_289891.main :=
  ⟨OMA.P_mo_289891.part1_proof.1, OMA.P_mo_289891.part1_proof.2,
   OMA.P_mo_289891.part2_proof, OMA.P_mo_289891.part3_proof,
   OMA.P_mo_289891.part4_proof⟩
