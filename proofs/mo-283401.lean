import OMAStatements.S_mo_283401
import Mathlib

private theorem weighted_select {α : Type*} [DecidableEq α]
    (c : α → ℝ) (k : ℕ) (s : Finset α) (t : α → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (ht0 : ∀ i ∈ s, 0 ≤ t i)
    (ht1 : ∀ i ∈ s, t i ≤ 1)
    (hk : (k : ℝ) ≤ ∑ i ∈ s, t i) :
    ∃ u : Finset α, u ⊆ s ∧ u.card = k ∧
      (∑ i ∈ u, c i) ≤ ∑ i ∈ s, t i * c i := by
  induction k generalizing s t with
  | zero =>
      refine ⟨∅, by simp, by simp, ?_⟩
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg (fun i hi => mul_nonneg (ht0 i hi) (hc i hi))
  | succ k ih =>
      have hs : s.Nonempty := by
        by_contra h
        have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        simp [he] at hk
        nlinarith
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s c hs
      let r : Finset α := s.erase i
      let T : ℝ := ∑ j ∈ r, t j
      let C : ℝ := ∑ j ∈ r, t j * c j
      have hsumt : t i + T = ∑ j ∈ s, t j := by
        exact Finset.add_sum_erase s t hi
      have hsumc : t i * c i + C = ∑ j ∈ s, t j * c j := by
        exact Finset.add_sum_erase s (fun j => t j * c j) hi
      have hR : (k : ℝ) ≤ T := by
        push_cast at hk
        linarith [ht1 i hi, hsumt]
      have hR0 : 0 ≤ T := by
        exact le_trans (Nat.cast_nonneg _) hR
      let lam : ℝ := if T = 0 then 0 else (k : ℝ) / T
      have hlam0 : 0 ≤ lam := by
        dsimp [lam]
        split_ifs with hzero
        · norm_num
        · exact div_nonneg (Nat.cast_nonneg _) hR0
      have hlam1 : lam ≤ 1 := by
        dsimp [lam]
        split_ifs with hzero
        · norm_num
        · have hTpos : 0 < T := lt_of_le_of_ne hR0 (Ne.symm hzero)
          apply (div_le_iff₀ hTpos).2
          nlinarith [hR]
      have hlamR : lam * T = (k : ℝ) := by
        by_cases hzero : T = 0
        · have hkzero : k = 0 := by exact_mod_cast (show (k:ℝ) = 0 by linarith [hR, hR0])
          simp [lam, hzero, hkzero]
        · simp [lam, hzero, div_mul_cancel₀]
      have hrlow : 1 - t i ≤ T - (k : ℝ) := by
        push_cast at hk
        linarith [hsumt]
      have hCbound : c i * T ≤ C := by
        calc
          c i * T = ∑ j ∈ r, t j * c i := by
            dsimp [T]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ ≤ ∑ j ∈ r, t j * c j := by
            apply Finset.sum_le_sum
            intro j hj
            apply mul_le_mul_of_nonneg_left
            · exact hmin j (Finset.mem_of_mem_erase hj)
            · exact ht0 j (Finset.mem_of_mem_erase hj)
          _ = C := rfl
      have ht'0 : ∀ j ∈ r, 0 ≤ lam * t j := by
        intro j hj
        exact mul_nonneg hlam0 (ht0 j (Finset.mem_of_mem_erase hj))
      have ht'1 : ∀ j ∈ r, lam * t j ≤ 1 := by
        intro j hj
        have a := ht1 j (Finset.mem_of_mem_erase hj)
        have b := ht0 j (Finset.mem_of_mem_erase hj)
        nlinarith [mul_nonneg (sub_nonneg.mpr hlam1) b]
      have hrmass : (∑ j ∈ r, lam * t j) = lam * T := by
        dsimp [T]
        rw [Finset.mul_sum]
      have hrge : (k : ℝ) ≤ ∑ j ∈ r, lam * t j := by
        rw [hrmass, hlamR]
      obtain ⟨u, hu, hcard, hcost⟩ := ih r (fun j => lam * t j)
        (fun j hj => hc j (Finset.mem_of_mem_erase hj)) ht'0 ht'1 hrge
      have hnot : i ∉ u := by
        intro hui
        exact (Finset.mem_erase.mp (hu hui)).1 rfl
      have hcost' : (∑ j ∈ u, c j) ≤ lam * C := by
        convert hcost using 1
        dsimp [C]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hslack : (1 - t i) * c i ≤ (1 - lam) * C := by
        have h1 := mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr hCbound)
        have h2 := mul_nonneg (hc i hi) (sub_nonneg.mpr hrlow)
        have h3 := congrArg (fun x : ℝ => x * c i) hlamR
        nlinarith [h1, h2, h3]
      refine ⟨insert i u, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact Finset.mem_of_mem_erase (hu hj)
      · simp [hnot, hcard]
      · rw [Finset.sum_insert hnot]
        nlinarith [hcost', hslack, hsumc]

private lemma sum_by_first {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (f : A × B → ℝ) :
    (∑ a : A, ∑ e ∈ E.filter (fun e => e.1 = a), f e) = ∑ e ∈ E, f e := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_283401.main := by
  intro A B _ _ _ _ E w x hw hx0 hx1 hrow
  classical
  have hfiber (a : A) : (E.filter (fun e => e.1 = a)).Nonempty := by
    by_contra h
    have he : E.filter (fun e => e.1 = a) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h
    have hlo := (hrow a).1
    simp [he] at hlo
    norm_num at hlo
  have hMin : ∀ a : A, ∃ e ∈ E.filter (fun e => e.1 = a),
      ∀ e' ∈ E.filter (fun e => e.1 = a), w e ≤ w e' := by
    intro a
    exact Finset.exists_min_image _ w (hfiber a)
  let pick : A → A × B := fun a => Classical.choose (hMin a)
  have hpick (a : A) : pick a ∈ E.filter (fun e => e.1 = a) :=
    (Classical.choose_spec (hMin a)).1
  have hpm (a : A) (e : A × B)
      (he : e ∈ E.filter (fun e => e.1 = a)) : w (pick a) ≤ w e :=
    (Classical.choose_spec (hMin a)).2 e he
  have hpickE (a : A) : pick a ∈ E := (Finset.mem_filter.mp (hpick a)).1
  have hpickfst (a : A) : (pick a).1 = a := (Finset.mem_filter.mp (hpick a)).2
  have hpickinj : Function.Injective pick := by
    intro a b h
    calc
      a = (pick a).1 := (hpickfst a).symm
      _ = (pick b).1 := congrArg Prod.fst h
      _ = b := hpickfst b
  let c : A → ℝ := fun a => w (pick a)
  let t : A → ℝ := fun a => ∑ e ∈ E.filter (fun e => e.1 = a), x e
  have hc : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ c a := by
    intro a ha
    exact hw (pick a) (hpickE a)
  have ht0 : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ t a := by
    intro a ha
    apply Finset.sum_nonneg
    intro e he
    exact hx0 e (Finset.mem_filter.mp he).1
  have ht1 : ∀ a ∈ (Finset.univ : Finset A), t a ≤ 1 := by
    intro a ha
    exact (hrow a).2
  have hsumt : (∑ a : A, t a) = ∑ e ∈ E, x e := by
    exact sum_by_first E x
  have htotal0 : 0 ≤ ∑ e ∈ E, x e := by
    apply Finset.sum_nonneg
    intro e he
    exact hx0 e he
  have hcost : (∑ a : A, t a * c a) ≤ ∑ e ∈ E, x e * w e := by
    calc
      (∑ a : A, t a * c a) =
          ∑ a : A, ∑ e ∈ E.filter (fun e => e.1 = a), x e * c a := by
        apply Finset.sum_congr rfl
        intro a ha
        dsimp [t]
        rw [Finset.sum_mul]
      _ ≤ ∑ a : A, ∑ e ∈ E.filter (fun e => e.1 = a), x e * w e := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_left (hpm a e he)
          (hx0 e (Finset.mem_filter.mp he).1)
      _ = ∑ e ∈ E, x e * w e := sum_by_first E (fun e => x e * w e)
  have hk : ((Nat.floor (∑ e ∈ E, x e) : ℕ) : ℝ) ≤ ∑ a : A, t a := by
    rw [hsumt]
    exact Nat.floor_le htotal0
  obtain ⟨u,hu,hucard,hucost⟩ :=
    weighted_select c (Nat.floor (∑ e ∈ E, x e)) Finset.univ t hc ht0 ht1 hk
  refine ⟨u.image pick, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨a,ha,rfl⟩
    exact hpickE a
  · intro a
    have hsub : (u.image pick).filter (fun e => e.1 = a) ⊆ {pick a} := by
      intro e he
      obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      have hbe' : (pick b).1 = a := by
        rw [← hbe] at he
        exact (Finset.mem_filter.mp he).2
      have hba : b = a := by
        calc
          b = (pick b).1 := (hpickfst b).symm
          _ = a := hbe'
      rw [← hbe, hba]
      simp
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.card_image_of_injective u hpickinj]
    exact hucard
  · have hsum : (∑ e ∈ u.image pick, w e) = ∑ a ∈ u, c a := by
      dsimp [c]
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hpickinj hab
    rw [hsum]
    exact hucost.trans hcost
