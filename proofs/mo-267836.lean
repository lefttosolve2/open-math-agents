import OMAStatements.S_mo_267836

open OMA.S_mo_267836

namespace MO267836

private noncomputable def L (w : Weights) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _, 0, _ => 0
  | _, _, 0 => 0
  | i + 1, j + 1, 1 => w (i + 1) (j + 1) + max (L w i (j + 1) 1) (L w (i + 1) j 1)
  | i + 1, j + 1, r + 2 =>
      max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) +
      min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) -
      L w i j (r + 1)

private lemma L_zero_left (w : Weights) (j r : ℕ) : L w 0 j r = 0 := by
  unfold L; simp

private lemma L_zero_mid (w : Weights) (i r : ℕ) : L w i 0 r = 0 := by
  cases i <;> (unfold L; simp)

private lemma L_zero_right (w : Weights) (i j : ℕ) : L w i j 0 = 0 := by
  cases i <;> cases j <;> (unfold L; simp)

private lemma L_succ_one (w : Weights) (i j : ℕ) :
    L w (i + 1) (j + 1) 1 = w (i + 1) (j + 1) + max (L w i (j + 1) 1) (L w (i + 1) j 1) := by
  conv_lhs => unfold L

private lemma L_succ_succ (w : Weights) (i j r : ℕ) :
    L w (i + 1) (j + 1) (r + 2) =
      max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) +
      min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) -
      L w i j (r + 1) := by
  conv_lhs => unfold L

private lemma L_props (m n : ℕ) (w : Weights) (hw : ∀ i j, InGrid m n i j → 0 ≤ w i j) :
    ∀ s : ℕ, ∀ i j : ℕ, i + j = s → i ≤ m → j ≤ n →
      (∀ r, 0 ≤ L w i j r) ∧
      (∀ r, (r = 0 ∨ min i j < r) → L w i j r = 0) ∧
      (∀ r, 0 < r → 0 < i → L w i j (r + 1) ≤ L w (i - 1) j r ∧ L w (i - 1) j r ≤ L w i j r) ∧
      (∀ r, 0 < r → 0 < j → L w i j (r + 1) ≤ L w i (j - 1) r ∧ L w i (j - 1) r ≤ L w i j r) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro i j hij him hjn
    cases i with
    | zero =>
      refine ⟨fun r => by simp [L_zero_left], fun r _ => L_zero_left w j r,
        fun _ _ h0 => by omega, fun r _ hj => ?_⟩
      simp [L_zero_left]
    | succ i =>
      cases j with
      | zero =>
        refine ⟨fun r => by simp [L_zero_mid], fun r _ => L_zero_mid w (i + 1) r,
          fun r _ _ => by simp [L_zero_mid], fun _ _ h0 => by omega⟩
      | succ j =>
        have h1 := ih (i + (j + 1)) (by omega) i (j + 1) rfl (by omega) hjn
        have h2 := ih ((i + 1) + j) (by omega) (i + 1) j rfl him (by omega)
        have h0 := ih (i + j) (by omega) i j rfl (by omega) (by omega)
        have hwij : 0 ≤ w (i + 1) (j + 1) := hw (i + 1) (j + 1) ⟨by omega, him, by omega, hjn⟩
        have h_up_le : ∀ r, 0 < r → L w i j r ≤ L w i (j + 1) r ∧ L w i j r ≤ L w (i + 1) j r := by
          intro r hr
          exact ⟨(h1.2.2.2 r hr (by omega)).2, (h2.2.2.1 r hr (by omega)).2⟩
        have h_dn_le : ∀ r, 0 < r → L w i (j + 1) (r + 1) ≤ L w i j r ∧ L w (i + 1) j (r + 1) ≤ L w i j r := by
          intro r hr
          exact ⟨(h1.2.2.2 r hr (by omega)).1, (h2.2.2.1 r hr (by omega)).1⟩
        have h_nonneg : ∀ r, 0 ≤ L w (i + 1) (j + 1) r := by
          intro r
          cases r with
          | zero => simp [L_zero_right]
          | succ r =>
            cases r with
            | zero =>
              rw [L_succ_one]
              have ha := h1.1 1
              have hb := h2.1 1
              linarith [le_max_left (L w i (j + 1) 1) (L w (i + 1) j 1)]
            | succ r =>
              rw [L_succ_succ]
              have ha' := h1.1 (r + 2)
              have hup := h_up_le (r + 1) (by omega)
              have hmin : L w i j (r + 1) ≤ min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) :=
                le_min hup.1 hup.2
              have hmax : 0 ≤ max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) :=
                le_trans ha' (le_max_left _ _)
              linarith
        have h_vanish : ∀ r, (r = 0 ∨ min (i + 1) (j + 1) < r) → L w (i + 1) (j + 1) r = 0 := by
          intro r hr
          rcases hr with rfl | hlt
          · exact L_zero_right w (i + 1) (j + 1)
          · cases r with
            | zero => omega
            | succ r =>
              cases r with
              | zero => omega
              | succ r =>
                rw [L_succ_succ]
                have ha' : L w i (j + 1) (r + 2) = 0 := h1.2.1 (r + 2) (Or.inr (by omega))
                have hb' : L w (i + 1) j (r + 2) = 0 := h2.2.1 (r + 2) (Or.inr (by omega))
                have hc : L w i j (r + 1) = 0 := h0.2.1 (r + 1) (Or.inr (by omega))
                have hmin0 : min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) = 0 := by
                  by_cases hij_le : i ≤ j
                  · have ha0 : L w i (j + 1) (r + 1) = 0 := h1.2.1 (r + 1) (Or.inr (by omega))
                    rw [ha0, min_eq_left (h2.1 (r + 1))]
                  · have hb0 : L w (i + 1) j (r + 1) = 0 := h2.2.1 (r + 1) (Or.inr (by omega))
                    rw [hb0, min_eq_right (h1.1 (r + 1))]
                rw [ha', hb', hc, hmin0]
                simp
        have h_inter1 : ∀ r, 0 < r →
            L w (i + 1) (j + 1) (r + 1) ≤ L w i (j + 1) r ∧
            L w i (j + 1) r ≤ L w (i + 1) (j + 1) r := by
          intro r hr
          cases r with
          | zero => omega
          | succ r =>
            constructor
            · rw [L_succ_succ]
              have hdn := h_dn_le (r + 1) (by omega)
              have hmax : max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) ≤ L w i j (r + 1) :=
                max_le hdn.1 hdn.2
              have hmin : min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) ≤ L w i (j + 1) (r + 1) :=
                min_le_left _ _
              linarith
            · cases r with
              | zero =>
                rw [L_succ_one]
                linarith [le_max_left (L w i (j + 1) 1) (L w (i + 1) j 1)]
              | succ r =>
                rw [L_succ_succ]
                have hup := h_up_le (r + 1) (by omega)
                have hmin : L w i j (r + 1) ≤ min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) :=
                  le_min hup.1 hup.2
                have hmax : L w i (j + 1) (r + 2) ≤ max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) :=
                  le_max_left _ _
                linarith
        have h_inter2 : ∀ r, 0 < r →
            L w (i + 1) (j + 1) (r + 1) ≤ L w (i + 1) j r ∧
            L w (i + 1) j r ≤ L w (i + 1) (j + 1) r := by
          intro r hr
          cases r with
          | zero => omega
          | succ r =>
            constructor
            · rw [L_succ_succ]
              have hdn := h_dn_le (r + 1) (by omega)
              have hmax : max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) ≤ L w i j (r + 1) :=
                max_le hdn.1 hdn.2
              have hmin : min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) ≤ L w (i + 1) j (r + 1) :=
                min_le_right _ _
              linarith
            · cases r with
              | zero =>
                rw [L_succ_one]
                linarith [le_max_right (L w i (j + 1) 1) (L w (i + 1) j 1)]
              | succ r =>
                rw [L_succ_succ]
                have hup := h_up_le (r + 1) (by omega)
                have hmin : L w i j (r + 1) ≤ min (L w i (j + 1) (r + 1)) (L w (i + 1) j (r + 1)) :=
                  le_min hup.1 hup.2
                have hmax : L w (i + 1) j (r + 2) ≤ max (L w i (j + 1) (r + 2)) (L w (i + 1) j (r + 2)) :=
                  le_max_right _ _
                linarith
        exact ⟨h_nonneg, h_vanish, fun r hr _ => h_inter1 r hr, fun r hr _ => h_inter2 r hr⟩

private lemma upRight_coord_ge {i j : ℕ} (p : OMA.S_mo_267836.Path i j) (hp : UpRight p) :
    ∀ a : Fin (i + j - 2 + 1), 1 ≤ (p a).1 ∧ 1 ≤ (p a).2 ∧
      (p a).1 + (p a).2 = a.val + 2 := by
  intro a
  rcases a with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : p ⟨0, hk⟩ = (1, 1) := hp.1
    rw [h0]; simp
  | succ k ih =>
    have hk' : k < i + j - 2 := by omega
    have hprev := ih (by omega)
    have hstep := hp.2.2 ⟨k, hk'⟩
    have hsucc : (⟨k, hk'⟩ : Fin (i + j - 2)).succ = ⟨k + 1, hk⟩ := rfl
    have hcast : (⟨k, hk'⟩ : Fin (i + j - 2)).castSucc = ⟨k, by omega⟩ := rfl
    rw [hsucc, hcast] at hstep
    rcases hstep with hstep | hstep <;> (rw [hstep]; dsimp at hprev ⊢; omega)

private lemma extend_path_left {i j : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (w : Weights)
    (p : OMA.S_mo_267836.Path (i - 1) j) (hp : UpRight p) :
    ∃ q : OMA.S_mo_267836.Path i j, UpRight q ∧ weight w q = weight w p + w i j := by
  let q : OMA.S_mo_267836.Path i j := fun a =>
    if h : a.val < i + j - 2 then p ⟨a.val, by omega⟩ else (i, j)
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0 : (0 : Fin (i + j - 2 + 1)).val < i + j - 2 := by
      change 0 < i + j - 2; omega
    simp only [q, h0, ↓reduceDIte]
    exact hp.1
  · simp only [q, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  · intro a
    by_cases ha : a.val + 1 < i + j - 2
    · have ha0 : a.val < i + j - 2 := by omega
      simp only [q, Fin.val_succ, Fin.val_castSucc, ha, ha0, ↓reduceDIte]
      have hst := hp.2.2 ⟨a.val, by omega⟩
      exact hst
    · have ha0 : a.val < i + j - 2 := a.isLt
      have ha_eq : a.val = (i - 1) + j - 2 := by omega
      have hlast : p ⟨a.val, by omega⟩ = (i - 1, j) := by
        have hfin : (⟨a.val, by omega⟩ : Fin ((i - 1) + j - 2 + 1)) = Fin.last ((i - 1) + j - 2) :=
          Fin.ext ha_eq
        rw [hfin]
        exact hp.2.1
      simp only [q, Fin.val_succ, Fin.val_castSucc, ha, ha0, ↓reduceDIte, hlast]
      left
      ext <;> (dsimp; try omega)
  · unfold weight
    rw [Fin.sum_univ_castSucc]
    have hlast : q (Fin.last (i + j - 2)) = (i, j) := by
      simp [q]
    rw [hlast]
    congr 1
    refine Finset.sum_bij (fun (a : Fin (i + j - 2)) _ => (⟨a.val, by omega⟩ : Fin ((i - 1) + j - 2 + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => Fin.ext (congrArg (fun x : Fin ((i - 1) + j - 2 + 1) => x.val) h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun a _ => by simp [q, a.isLt])

private lemma extend_path_down {i j : ℕ} (hi : 1 ≤ i) (hj : 2 ≤ j) (w : Weights)
    (p : OMA.S_mo_267836.Path i (j - 1)) (hp : UpRight p) :
    ∃ q : OMA.S_mo_267836.Path i j, UpRight q ∧ weight w q = weight w p + w i j := by
  let q : OMA.S_mo_267836.Path i j := fun a =>
    if h : a.val < i + j - 2 then p ⟨a.val, by omega⟩ else (i, j)
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0 : (0 : Fin (i + j - 2 + 1)).val < i + j - 2 := by
      change 0 < i + j - 2; omega
    simp only [q, h0, ↓reduceDIte]
    exact hp.1
  · simp only [q, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  · intro a
    by_cases ha : a.val + 1 < i + j - 2
    · have ha0 : a.val < i + j - 2 := by omega
      simp only [q, Fin.val_succ, Fin.val_castSucc, ha, ha0, ↓reduceDIte]
      exact hp.2.2 ⟨a.val, by omega⟩
    · have ha0 : a.val < i + j - 2 := a.isLt
      have ha_eq : a.val = i + (j - 1) - 2 := by omega
      have hlast : p ⟨a.val, by omega⟩ = (i, j - 1) := by
        have hfin : (⟨a.val, by omega⟩ : Fin (i + (j - 1) - 2 + 1)) = Fin.last (i + (j - 1) - 2) :=
          Fin.ext ha_eq
        rw [hfin]
        exact hp.2.1
      simp only [q, Fin.val_succ, Fin.val_castSucc, ha, ha0, ↓reduceDIte, hlast]
      right
      ext <;> (dsimp; try omega)
  · unfold weight
    rw [Fin.sum_univ_castSucc]
    have hlast : q (Fin.last (i + j - 2)) = (i, j) := by
      simp [q]
    rw [hlast]
    congr 1
    refine Finset.sum_bij (fun (a : Fin (i + j - 2)) _ => (⟨a.val, by omega⟩ : Fin (i + (j - 1) - 2 + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => Fin.ext (congrArg (fun x : Fin (i + (j - 1) - 2 + 1) => x.val) h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun a _ => by simp [q, a.isLt])

private lemma path_opt (m n : ℕ) (w : Weights) (hw : ∀ i j, InGrid m n i j → 0 ≤ w i j) :
    ∀ s : ℕ, ∀ i j : ℕ, i + j = s → InGrid m n i j →
      (∃ p : OMA.S_mo_267836.Path i j, UpRight p ∧ weight w p = L w i j 1) ∧
      (∀ p : OMA.S_mo_267836.Path i j, UpRight p → weight w p ≤ L w i j 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro i j hij hgrid
    rcases hgrid with ⟨hi1, him, hj1, hjn⟩
    by_cases h11 : i = 1 ∧ j = 1
    · rcases h11 with ⟨rfl, rfl⟩
      have hL11 : L w 1 1 1 = w 1 1 := by
        rw [L_succ_one, L_zero_left, L_zero_mid, max_self, add_zero]
      rw [hL11]
      refine ⟨⟨fun _ => (1, 1), ⟨rfl, rfl, fun a => Fin.elim0 a⟩, by simp [weight]⟩, fun p hp => ?_⟩
      have hp0 : p 0 = (1, 1) := hp.1
      have hsum : weight w p = w 1 1 := by
        unfold weight
        rw [Fin.sum_univ_one, hp0]
      linarith
    · have hgt : 0 < i + j - 2 := by omega
      have hL_eq : L w i j 1 = w i j + max (L w (i - 1) j 1) (L w i (j - 1) 1) := by
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        exact L_succ_one w i' j'
      constructor
      · by_cases hi2 : 2 ≤ i
        · by_cases hj2 : 2 ≤ j
          · obtain ⟨⟨p1, hp1, hw1⟩, _⟩ := ih (i - 1 + j) (by omega) (i - 1) j rfl ⟨by omega, by omega, hj1, hjn⟩
            obtain ⟨⟨p2, hp2, hw2⟩, _⟩ := ih (i + (j - 1)) (by omega) i (j - 1) rfl ⟨hi1, him, by omega, by omega⟩
            by_cases hcmp : L w (i - 1) j 1 ≤ L w i (j - 1) 1
            · obtain ⟨q, hq, hqw⟩ := extend_path_down hi1 hj2 w p2 hp2
              refine ⟨q, hq, ?_⟩
              rw [hqw, hw2, hL_eq, max_eq_right hcmp]; ring
            · obtain ⟨q, hq, hqw⟩ := extend_path_left hi2 hj1 w p1 hp1
              refine ⟨q, hq, ?_⟩
              rw [hqw, hw1, hL_eq, max_eq_left (le_of_not_ge hcmp)]; ring
          · have hj_eq : j = 1 := by omega
            subst hj_eq
            obtain ⟨⟨p1, hp1, hw1⟩, _⟩ := ih (i - 1 + 1) (by omega) (i - 1) 1 rfl ⟨by omega, by omega, Nat.zero_lt_one, hjn⟩
            obtain ⟨q, hq, hqw⟩ := extend_path_left hi2 le_rfl w p1 hp1
            have h0 : L w i 0 1 = 0 := L_zero_mid w i 1
            have hnn : 0 ≤ L w (i - 1) 1 1 := (L_props m n w hw (i - 1 + 1) (i - 1) 1 rfl (by omega) hjn).1 1
            refine ⟨q, hq, ?_⟩
            rw [hqw, hw1, hL_eq, h0, max_eq_left hnn]; ring
        · have hi_eq : i = 1 := by omega
          have hj2 : 2 ≤ j := by omega
          subst hi_eq
          obtain ⟨⟨p2, hp2, hw2⟩, _⟩ := ih (1 + (j - 1)) (by omega) 1 (j - 1) rfl ⟨Nat.zero_lt_one, him, by omega, by omega⟩
          obtain ⟨q, hq, hqw⟩ := extend_path_down le_rfl hj2 w p2 hp2
          have h0 : L w 0 j 1 = 0 := L_zero_left w j 1
          have hnn : 0 ≤ L w 1 (j - 1) 1 := (L_props m n w hw (1 + (j - 1)) 1 (j - 1) rfl him (by omega)).1 1
          refine ⟨q, hq, ?_⟩
          rw [hqw, hw2, hL_eq, h0, max_eq_right hnn]; ring
      · intro p hp
        let a_prev : Fin (i + j - 2) := ⟨i + j - 3, by omega⟩
        have hstep := hp.2.2 a_prev
        have hsucc_eq : a_prev.succ = Fin.last (i + j - 2) := Fin.ext (by dsimp [a_prev]; omega)
        rw [hsucc_eq, hp.2.1] at hstep
        have hcoord := upRight_coord_ge p hp a_prev.castSucc
        have hsplit_w : weight w p = (∑ a : Fin (i + j - 2), w (p a.castSucc).1 (p a.castSucc).2) + w i j := by
          unfold weight
          rw [Fin.sum_univ_castSucc, hp.2.1]
        rcases hstep with hstep | hstep
        · have hp_prev : p a_prev.castSucc = (i - 1, j) := by
            have h1 := congrArg Prod.fst hstep
            have h2 := congrArg Prod.snd hstep
            dsimp at h1 h2
            ext <;> omega
          have hi2 : 2 ≤ i := by
            have h1 := hcoord.1
            rw [hp_prev] at h1
            dsimp at h1
            omega
          let p' : OMA.S_mo_267836.Path (i - 1) j := fun a => p ⟨a.val, by omega⟩
          have hp' : UpRight p' := by
            refine ⟨hp.1, ?_, fun a => ?_⟩
            · have hfin : (⟨(Fin.last ((i - 1) + j - 2)).val, by omega⟩ : Fin (i + j - 2 + 1)) =
                  a_prev.castSucc := Fin.ext (by dsimp [a_prev]; omega)
              change p ⟨(Fin.last ((i - 1) + j - 2)).val, by omega⟩ = (i - 1, j)
              rw [hfin, hp_prev]
            · exact hp.2.2 ⟨a.val, by omega⟩
          have hwp' : weight w p' = ∑ a : Fin (i + j - 2), w (p a.castSucc).1 (p a.castSucc).2 := by
            unfold weight
            refine Finset.sum_bij (fun (a : Fin ((i - 1) + j - 2 + 1)) _ => (⟨a.val, by omega⟩ : Fin (i + j - 2)))
              (fun _ _ => Finset.mem_univ _)
              (fun a1 _ a2 _ h => Fin.ext (congrArg (fun x : Fin (i + j - 2) => x.val) h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun a _ => rfl)
          have hle := (ih (i - 1 + j) (by omega) (i - 1) j rfl ⟨by omega, by omega, hj1, hjn⟩).2 p' hp'
          rw [hsplit_w, ← hwp', hL_eq]
          linarith [le_max_left (L w (i - 1) j 1) (L w i (j - 1) 1)]
        · have hp_prev : p a_prev.castSucc = (i, j - 1) := by
            have h1 := congrArg Prod.fst hstep
            have h2 := congrArg Prod.snd hstep
            dsimp at h1 h2
            ext <;> omega
          have hj2 : 2 ≤ j := by
            have h2 := hcoord.2.1
            rw [hp_prev] at h2
            dsimp at h2
            omega
          let p' : OMA.S_mo_267836.Path i (j - 1) := fun a => p ⟨a.val, by omega⟩
          have hp' : UpRight p' := by
            refine ⟨hp.1, ?_, fun a => ?_⟩
            · have hfin : (⟨(Fin.last (i + (j - 1) - 2)).val, by omega⟩ : Fin (i + j - 2 + 1)) =
                  a_prev.castSucc := Fin.ext (by dsimp [a_prev]; omega)
              change p ⟨(Fin.last (i + (j - 1) - 2)).val, by omega⟩ = (i, j - 1)
              rw [hfin, hp_prev]
            · exact hp.2.2 ⟨a.val, by omega⟩
          have hwp' : weight w p' = ∑ a : Fin (i + j - 2), w (p a.castSucc).1 (p a.castSucc).2 := by
            unfold weight
            refine Finset.sum_bij (fun (a : Fin (i + (j - 1) - 2 + 1)) _ => (⟨a.val, by omega⟩ : Fin (i + j - 2)))
              (fun _ _ => Finset.mem_univ _)
              (fun a1 _ a2 _ h => Fin.ext (congrArg (fun x : Fin (i + j - 2) => x.val) h))
              (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun a _ => rfl)
          have hle := (ih (i + (j - 1)) (by omega) i (j - 1) rfl ⟨hi1, him, by omega, by omega⟩).2 p' hp'
          rw [hsplit_w, ← hwp', hL_eq]
          linarith [le_max_right (L w (i - 1) j 1) (L w i (j - 1) 1)]

end MO267836

theorem OMA.solution : type_of% @OMA.S_mo_267836.main := by
  intro m n w hw
  refine ⟨MO267836.L w, ⟨?_, ?_, ?_⟩, fun i j hgrid => MO267836.path_opt m n w hw (i + j) i j rfl hgrid⟩
  · intro i j r him hjn
    exact (MO267836.L_props m n w hw (i + j) i j rfl him hjn).1 r
  · intro i j r him hjn hr
    exact (MO267836.L_props m n w hw (i + j) i j rfl him hjn).2.1 r hr
  · intro i j hgrid
    rcases hgrid with ⟨hi1, him, hj1, hjn⟩
    have hp := MO267836.L_props m n w hw (i + j) i j rfl him hjn
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    refine ⟨MO267836.L_succ_one w i' j', fun r hr => ?_⟩
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have h1 := hp.2.2.1 (r' + 1) (by omega) (by omega)
    have h2 := hp.2.2.2 (r' + 1) (by omega) (by omega)
    exact ⟨MO267836.L_succ_succ w i' j' r', h1.1, h1.2, h2.1, h2.2⟩
