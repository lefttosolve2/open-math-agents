import OMAStatements.S_mo_453855
import Mathlib

open OMA.S_mo_453855

theorem OMA.aux_nonneg (n : ℕ) : ∀ (t : ℕ) (s : Tasks n), 0 ≤ survival t s := by
  intro t
  induction t with
  | zero =>
    intro s
    unfold survival
    split_ifs <;> norm_num
  | succ t ih =>
    intro s
    unfold survival
    split_ifs
    · exact le_rfl
    · exact div_nonneg (add_nonneg (ih s) (Finset.sum_nonneg fun u _ => ih _)) (by positivity)

theorem OMA.aux_empty (n k : ℕ) :
    HasSum (fun t => survival t (∅ : Tasks n)) ((meanSteps k (∅ : Tasks n) : ℚ) : ℝ) := by
  have h0 : (fun t => survival t (∅ : Tasks n)) = fun _ => 0 := by
    funext t
    cases t <;> simp [survival]
  have hm : meanSteps k (∅ : Tasks n) = 0 := by
    cases k <;> simp [meanSteps]
  rw [h0, hm]
  simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)

theorem OMA.aux_main (n : ℕ) : ∀ k (s : Tasks n), s.card ≤ k →
    HasSum (fun t => survival t s) ((meanSteps k s : ℚ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact OMA.aux_empty n 0
  | succ k ih =>
    intro s hs
    by_cases he : s = ∅
    · subst he
      exact OMA.aux_empty n _
    have hne : (ready s).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := Fin n × Fin n)).has_min (↑s : Set _) ⟨x, hx⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, fun a ha hab => ?_⟩⟩
      by_contra h
      exact hmin a ha (lt_of_le_of_ne hab fun e => h (le_of_eq e.symm))
    have hc : (moves s).card + 1 = 2 ^ (ready s).card := by
      unfold moves
      rw [Finset.card_erase_add_one (Finset.empty_mem_powerset _), Finset.card_powerset]
    have hIH : ∀ u ∈ moves s, HasSum (fun t => survival t (s \ u))
        ((meanSteps k (s \ u) : ℚ) : ℝ) := by
      intro u hu
      apply ih
      obtain ⟨hne0, hpow⟩ := Finset.mem_erase.mp hu
      have hsub : u ⊆ ready s := Finset.mem_powerset.mp hpow
      have hus : u ⊆ s := hsub.trans (Finset.filter_subset _ _)
      have hss : s \ u ⊂ s :=
        Finset.sdiff_ssubset hus (Finset.nonempty_iff_ne_empty.mpr hne0)
      have := Finset.card_lt_card hss
      omega
    obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ∑ u ∈ moves s, ((meanSteps k (s \ u) : ℚ) : ℝ) := ⟨_, rfl⟩
    have hG : HasSum (fun t => ∑ u ∈ moves s, survival t (s \ u)) G := by
      rw [hGdef]
      exact hasSum_sum hIH
    have hG0 : 0 ≤ G :=
      hG.nonneg (fun t => Finset.sum_nonneg fun u _ => OMA.aux_nonneg n t _)
    have hr : 1 ≤ (ready s).card := Finset.card_pos.mpr hne
    have h2n : 2 ^ 1 ≤ 2 ^ (ready s).card := Nat.pow_le_pow_right (by norm_num) hr
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 ^ (ready s).card := ⟨_, rfl⟩
    have hc2 : (2:ℝ) ≤ c := by
      rw [hcdef]
      exact_mod_cast (by simpa using h2n)
    have hcpos : 0 < c := by linarith
    have hc0 : c ≠ 0 := ne_of_gt hcpos
    have hcm1 : 0 < c - 1 := by linarith
    have hc1 : c - 1 ≠ 0 := ne_of_gt hcm1
    have hm : ((moves s).card : ℝ) = c - 1 := by
      have := congrArg (Nat.cast (R := ℝ)) hc
      push_cast at this
      rw [hcdef]
      linarith
    have hrec : ∀ t, survival (t + 1) s
        = (survival t s + ∑ u ∈ moves s, survival t (s \ u)) / c := by
      intro t
      rw [hcdef]
      simp only [survival, he, if_false]
    have h0 : survival 0 s = 1 := by simp [survival, he]
    obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (c + G) / (c - 1) := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by
      rw [hBdef]
      exact div_nonneg (by linarith) hcm1.le
    have hBeq : (B + G) / c + 1 = B := by
      rw [hBdef]
      field_simp
      ring
    have hbound : ∀ N, ∑ t ∈ Finset.range N, survival t s ≤ B := by
      intro N
      induction N with
      | zero => simpa using hB0
      | succ N ihN =>
        rw [Finset.sum_range_succ']
        have e : ∑ i ∈ Finset.range N, survival (i + 1) s
            = (∑ i ∈ Finset.range N, survival i s
              + ∑ i ∈ Finset.range N, ∑ u ∈ moves s, survival i (s \ u)) / c := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl (fun i _ => hrec i)
        have hGN : ∑ i ∈ Finset.range N, ∑ u ∈ moves s, survival i (s \ u) ≤ G :=
          sum_le_hasSum _ (fun i _ => Finset.sum_nonneg fun u _ => OMA.aux_nonneg n i _) hG
        rw [e, h0]
        have : (∑ i ∈ Finset.range N, survival i s
              + ∑ i ∈ Finset.range N, ∑ u ∈ moves s, survival i (s \ u)) / c ≤ (B + G) / c :=
          div_le_div_of_nonneg_right (by linarith) hcpos.le
        linarith
    have hsum : Summable (fun t => survival t s) :=
      summable_of_sum_range_le (fun t => OMA.aux_nonneg n t s) hbound
    obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑' t, survival t s := ⟨_, rfl⟩
    have hS : HasSum (fun t => survival t s) S := by
      rw [hSdef]
      exact hsum.hasSum
    have h1 : HasSum (fun t => survival (t + 1) s)
        (S - ∑ i ∈ Finset.range 1, survival i s) := (hasSum_nat_add_iff' 1).mpr hS
    have h2 : HasSum (fun t => survival (t + 1) s) ((S + G) / c) := by
      have e : (fun t => survival (t + 1) s)
          = fun t => (survival t s + ∑ u ∈ moves s, survival t (s \ u)) / c := funext hrec
      rw [e]
      exact (hS.add hG).div_const c
    have heq := h1.unique h2
    rw [Finset.sum_range_one, h0] at heq
    have h3 : (S - 1) * c = S + G := by
      rw [heq]
      field_simp
    have hms : ((meanSteps (k + 1) s : ℚ) : ℝ)
        = (((moves s).card : ℝ) + 1 + G) / ((moves s).card : ℝ) := by
      rw [meanSteps, if_neg he]
      push_cast
      rw [hGdef]
    rw [hms, hm]
    have h4 : (c - 1 + 1 + G) / (c - 1) = S := by
      rw [div_eq_iff hc1]
      linarith [h3, mul_comm S c]
    rw [h4]
    exact hS

open OMA.S_mo_453855 in
theorem OMA.solution : type_of% @OMA.S_mo_453855.main := by
  intro n
  have h := OMA.aux_main n (n * n) (Finset.univ : Tasks n) (by simp [Finset.card_univ])
  exact h
