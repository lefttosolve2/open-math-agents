import OMAReductions.R_mo_398032_R1

-- Step mo-398032.R1.H1: hypothesis H1 of reduction mo-398032.R1
-- Credit: @ordinarybob

open OMA.S_mo_398032

namespace OMA.P_mo_398032_R1_H1

private def invSet {n : ℕ} (r r' : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => r p.1 < r p.2 ∧ r' p.2 < r' p.1)

private lemma strictMono_perm_eq_id {n : ℕ} (f : Equiv.Perm (Fin n))
    (hf : ∀ x y : Fin n, x < y → f x ≤ f y) : ∀ x : Fin n, f x = x := by
  have hsm : StrictMono f := fun x y hxy =>
    lt_of_le_of_ne (hf x y hxy) (fun heq => ne_of_lt hxy (f.injective heq))
  have hge : ∀ k : ℕ, ∀ x : Fin n, x.val = k → k ≤ (f x).val := by
    intro k
    induction k with
    | zero => intro x _; exact Nat.zero_le _
    | succ k ih =>
      intro x hx
      have hk : k < n := by omega
      let x₀ : Fin n := ⟨k, hk⟩
      have hlt : x₀ < x := by
        show k < x.val
        omega
      have h1 : k ≤ (f x₀).val := ih x₀ rfl
      have h2 : (f x₀).val < (f x).val := hsm hlt
      omega
  have hsymm_ge : ∀ x : Fin n, x.val ≤ (f.symm x).val := by
    have hsm' : ∀ x y : Fin n, x < y → f.symm x ≤ f.symm y := by
      intro x y hxy
      by_contra hlt
      push Not at hlt
      have := hsm hlt
      simp at this
      exact not_lt_of_ge (le_of_lt this) hxy
    have hsm_strict : StrictMono f.symm := fun x y hxy =>
      lt_of_le_of_ne (hsm' x y hxy) (fun heq => ne_of_lt hxy (f.symm.injective heq))
    have hge' : ∀ k : ℕ, ∀ x : Fin n, x.val = k → k ≤ (f.symm x).val := by
      intro k
      induction k with
      | zero => intro x _; exact Nat.zero_le _
      | succ k ih =>
        intro x hx
        have hk : k < n := by omega
        let x₀ : Fin n := ⟨k, hk⟩
        have hlt : x₀ < x := by
          show k < x.val
          omega
        have h1 : k ≤ (f.symm x₀).val := ih x₀ rfl
        have h2 : (f.symm x₀).val < (f.symm x).val := hsm_strict hlt
        omega
    intro x
    exact hge' x.val x rfl
  intro x
  have h1 : x.val ≤ (f x).val := hge x.val x rfl
  have h2 : (f x).val ≤ x.val := by
    have := hsymm_ge (f x)
    simpa using this
  exact Fin.ext (le_antisymm h2 h1)

private lemma eq_of_invSet_empty {n : ℕ} {r r' : Equiv.Perm (Fin n)}
    (h : invSet r r' = ∅) : r = r' := by
  have hmono : ∀ x y : Fin n, x < y → (r.symm.trans r') x ≤ (r.symm.trans r') y := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have hmem : (r.symm x, r.symm y) ∈ invSet r r' := by
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simpa using hxy, hlt⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  have hid := strictMono_perm_eq_id (r.symm.trans r') hmono
  apply Equiv.ext
  intro a
  have := hid (r a)
  simpa using this.symm

private lemma exists_adj_inv {n : ℕ} {r r' : Equiv.Perm (Fin n)}
    (hne : (invSet r r').Nonempty) :
    ∃ i j : Fin n, (r j).val = (r i).val + 1 ∧ r' j < r' i := by
  by_contra hno
  push Not at hno
  have hstep : ∀ k : ℕ, ∀ (hk : k + 1 < n),
      r' (r.symm ⟨k, by omega⟩) ≤ r' (r.symm ⟨k + 1, hk⟩) := by
    intro k hk
    have h := hno (r.symm ⟨k, by omega⟩) (r.symm ⟨k + 1, hk⟩)
    simp only [Equiv.apply_symm_apply] at h
    exact h trivial
  have hchain : ∀ d : ℕ, ∀ k : ℕ, ∀ (hk : k + d < n),
      r' (r.symm ⟨k, by omega⟩) ≤ r' (r.symm ⟨k + d, hk⟩) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      exact le_rfl
    | succ d ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := hstep (k + d) (by omega)
      exact le_trans h1 h2
  rcases hne with ⟨⟨a, b⟩, hab⟩
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  rcases hab with ⟨hrab, hr'ba⟩
  have hlt : (r a).val < (r b).val := hrab
  have hd : (r a).val + ((r b).val - (r a).val) < n := by omega
  have hle := hchain ((r b).val - (r a).val) (r a).val hd
  have ha_eq : (⟨(r a).val, by omega⟩ : Fin n) = r a := Fin.ext rfl
  have hb_eq : (⟨(r a).val + ((r b).val - (r a).val), hd⟩ : Fin n) = r b :=
    Fin.ext (by dsimp only; omega)
  rw [ha_eq, hb_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hle
  exact not_lt_of_ge hle hr'ba

private lemma swap_step_order_preserved {n : ℕ} {r : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : (r j).val = (r i).val + 1) (a b : Fin n)
    (h1 : ¬ (a = i ∧ b = j)) (h2 : ¬ (a = j ∧ b = i)) :
    ((Equiv.swap i j).trans r) a < ((Equiv.swap i j).trans r) b ↔ r a < r b := by
  have hij : i ≠ j := by
    intro heq
    rw [heq] at hadj
    omega
  have hne_val : ∀ x : Fin n, x ≠ i → x ≠ j →
      (r x).val ≠ (r i).val ∧ (r x).val ≠ (r i).val + 1 := by
    intro x hxi hxj
    refine ⟨fun h => hxi (r.injective (Fin.ext h)), fun h => hxj (r.injective (Fin.ext (h.trans hadj.symm)))⟩
  change (((Equiv.swap i j).trans r) a).val < (((Equiv.swap i j).trans r) b).val ↔
    (r a).val < (r b).val
  by_cases hai : a = i
  · rw [hai]
    by_cases hbi : b = i
    · rw [hbi]; simp
    · by_cases hbj : b = j
      · exact (h1 ⟨hai, hbj⟩).elim
      · have ⟨hb1, hb2⟩ := hne_val b hbi hbj
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hbj]
        omega
  · by_cases haj : a = j
    · rw [haj]
      by_cases hbi : b = i
      · exact (h2 ⟨haj, hbi⟩).elim
      · by_cases hbj : b = j
        · rw [hbj]; simp
        · have ⟨hb1, hb2⟩ := hne_val b hbi hbj
          simp only [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj]
          omega
    · have ⟨ha1, ha2⟩ := hne_val a hai haj
      by_cases hbi : b = i
      · rw [hbi]
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai haj]
        omega
      · by_cases hbj : b = j
        · rw [hbj]; simp
          simp only [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hai haj]
          omega
        · simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hai haj,
            Equiv.swap_apply_of_ne_of_ne hbi hbj]

private lemma invSet_swap_eq_erase {n : ℕ} {r r' : Equiv.Perm (Fin n)} {i j : Fin n}
    (hadj : (r j).val = (r i).val + 1) (hr' : r' j < r' i) :
    invSet ((Equiv.swap i j).trans r) r' = (invSet r r').erase (i, j) := by
  ext ⟨a, b⟩
  simp only [invSet, Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases h1 : a = i ∧ b = j
  · rcases h1 with ⟨ha, hb⟩
    rw [ha, hb]
    constructor
    · rintro ⟨hlt, _⟩
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
      change (r j).val < (r i).val at hlt
      omega
    · rintro ⟨hne, _⟩
      exact (hne ⟨rfl, rfl⟩).elim
  · by_cases h2 : a = j ∧ b = i
    · rcases h2 with ⟨rfl, rfl⟩
      constructor
      · rintro ⟨_, hlt'⟩
        exact (not_lt_of_gt hr' hlt').elim
      · rintro ⟨_, _, hlt'⟩
        exact (not_lt_of_gt hr' hlt').elim
    · rw [swap_step_order_preserved hadj a b h1 h2]
      simp [h1]

private lemma bubble_chain {n : ℕ} (r' : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, ∀ r : Equiv.Perm (Fin n), (invSet r r').card = k →
      ∃ (t : ℕ) (F : ℕ → Equiv.Perm (Fin n)),
        F 0 = r ∧ F t = r' ∧
        (∀ m < t, IsAdjSwapStep F m) ∧
        (∀ a b : Fin n, r a ≤ r b → r' a ≤ r' b → ∀ m ≤ t, F m a ≤ F m b) ∧
        (∀ u v : Fin n, u ≠ v → swapCount F t u v ≤ 1) ∧
        (∀ u v : Fin n, u ≠ v → r u ≤ r v → r' u ≤ r' v → swapCount F t u v = 0) := by
  intro k
  induction k with
  | zero =>
    intro r hcard
    have hempty : invSet r r' = ∅ := Finset.card_eq_zero.mp hcard
    have heq : r = r' := eq_of_invSet_empty hempty
    subst heq
    refine ⟨0, fun _ => r, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro m hm; omega
    · intro a b hab _ m _; exact hab
    · intro u v _; simp [swapCount]
    · intro u v _ _ _; simp [swapCount]
  | succ k ih =>
    intro r hcard
    have hne : (invSet r r').Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, j, hadj, hr'⟩ := exists_adj_inv hne
    have hij : i ≠ j := by
      intro h; rw [h] at hadj; omega
    have hmem : (i, j) ∈ invSet r r' := by
      simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨show (r i).val < (r j).val by omega, hr'⟩
    let r₁ : Equiv.Perm (Fin n) := (Equiv.swap i j).trans r
    have hcard1 : (invSet r₁ r').card = k := by
      rw [invSet_swap_eq_erase hadj hr', Finset.card_erase_of_mem hmem, hcard]
      omega
    obtain ⟨t₁, F₁, hF₁0, hF₁t, hF₁step, hF₁mono, hF₁sc1, hF₁sc0⟩ := ih r₁ hcard1
    let F : ℕ → Equiv.Perm (Fin n) := fun m =>
      match m with
      | 0 => r
      | m' + 1 => F₁ m'
    have hF0 : F 0 = r := rfl
    have hF1 : F 1 = r₁ := hF₁0
    have hstep0 : ∀ x : Fin n, F 1 x ≠ F 0 x ↔ x = i ∨ x = j := by
      intro x
      rw [hF1, hF0]
      simp only [r₁, Equiv.trans_apply]
      constructor
      · intro hne_x
        by_contra hnot
        push Not at hnot
        rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2] at hne_x
        exact hne_x rfl
      · rintro (rfl | rfl)
        · rw [Equiv.swap_apply_left]
          exact fun h => hij (r.injective h.symm)
        · rw [Equiv.swap_apply_right]
          exact fun h => hij (r.injective h)
    have hsc_split : ∀ u v : Fin n,
        swapCount F (t₁ + 1) u v =
          (if F 1 u ≠ F 0 u ∧ F 1 v ≠ F 0 v then 1 else 0) + swapCount F₁ t₁ u v := by
      intro u v
      unfold swapCount
      let P_F : ℕ → Prop := fun m => F (m + 1) u ≠ F m u ∧ F (m + 1) v ≠ F m v
      let P_F1 : ℕ → Prop := fun m => F₁ (m + 1) u ≠ F₁ m u ∧ F₁ (m + 1) v ≠ F₁ m v
      have hsucc : (Finset.range (t₁ + 1)).filter P_F =
          ((if P_F 0 then {0} else ∅) : Finset ℕ) ∪
            ((Finset.range t₁).filter P_F1).map
              ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext m
        cases m with
        | zero =>
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk, Nat.succ_ne_zero, and_false, exists_false, or_false]
          by_cases h0 : P_F 0
          · simp [h0]
          · simp [h0]
        | succ m' =>
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          have hnot0 : m' + 1 ∉ (if P_F 0 then ({0} : Finset ℕ) else ∅) := by
            split_ifs <;> simp
          simp only [hnot0, false_or]
          constructor
          · rintro ⟨hm, hp⟩
            refine ⟨m', ⟨by omega, ?_⟩, rfl⟩
            exact hp
          · rintro ⟨a, ⟨ha, hpa⟩, heq⟩
            have ha' : a = m' := Nat.succ.inj heq
            subst ha'
            exact ⟨by omega, hpa⟩
      have hdisj : Disjoint ((if P_F 0 then ({0} : Finset ℕ) else ∅) : Finset ℕ)
          (((Finset.range t₁).filter P_F1).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hm2
        rcases hm2 with ⟨a, _, rfl⟩
        split_ifs at hm1 <;> simp at hm1
      change ((Finset.range (t₁ + 1)).filter P_F).card =
        (if P_F 0 then 1 else 0) + ((Finset.range t₁).filter P_F1).card
      rw [hsucc, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      by_cases h0 : P_F 0 <;> simp [h0]
    have hmonor1 : ∀ a b : Fin n, r a ≤ r b → r' a ≤ r' b → r₁ a ≤ r₁ b := by
      intro a b hab hab'
      by_cases heq : a = b
      · subst heq; exact le_rfl
      · have hlt : r a < r b := lt_of_le_of_ne hab (fun h => heq (r.injective h))
        have h1 : ¬ (a = i ∧ b = j) := by
          rintro ⟨rfl, rfl⟩
          exact not_lt_of_ge hab' hr'
        have h2 : ¬ (a = j ∧ b = i) := by
          rintro ⟨ha, hb⟩
          rw [ha, hb] at hlt
          change (r j).val < (r i).val at hlt
          omega
        exact le_of_lt ((swap_step_order_preserved hadj a b h1 h2).mpr hlt)
    refine ⟨t₁ + 1, F, rfl, hF₁t, ?_, ?_, ?_, ?_⟩
    · intro m hm
      cases m with
      | zero =>
        exact ⟨i, j, hadj, hF1⟩
      | succ m' =>
        exact hF₁step m' (by omega)
    · intro a b hab hab' m hm
      cases m with
      | zero => exact hab
      | succ m' => exact hF₁mono a b (hmonor1 a b hab hab') hab' m' (by omega)
    · intro u v huv
      rw [hsc_split u v]
      by_cases h0 : F 1 u ≠ F 0 u ∧ F 1 v ≠ F 0 v
      · rw [if_pos h0]
        have hu := (hstep0 u).mp h0.1
        have hv := (hstep0 v).mp h0.2
        have hji_r1 : r₁ j ≤ r₁ i := by
          simp only [r₁, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
          change (r i).val ≤ (r j).val
          omega
        have hji_r' : r' j ≤ r' i := le_of_lt hr'
        have hsc0_ji : swapCount F₁ t₁ j i = 0 := hF₁sc0 j i hij.symm hji_r1 hji_r'
        have hsc_symm : ∀ x y : Fin n, swapCount F₁ t₁ x y = swapCount F₁ t₁ y x := by
          intro x y
          unfold swapCount
          congr 1
          ext m
          simp only [Finset.mem_filter, and_comm]
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact (huv (hu.trans hv.symm)).elim
        · rw [hu, hv, hsc_symm i j, hsc0_ji]
        · rw [hu, hv, hsc0_ji]
        · exact (huv (hu.trans hv.symm)).elim
      · rw [if_neg h0, zero_add]
        exact hF₁sc1 u v huv
    · intro u v huv_ne huv huv'
      rw [hsc_split u v]
      have hnot0 : ¬ (F 1 u ≠ F 0 u ∧ F 1 v ≠ F 0 v) := by
        intro h0
        have hu := (hstep0 u).mp h0.1
        have hv := (hstep0 v).mp h0.2
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact huv_ne (hu.trans hv.symm)
        · rw [hu, hv] at huv'
          exact not_lt_of_ge huv' hr'
        · rw [hu, hv] at huv
          have : (r j).val ≤ (r i).val := huv
          omega
        · exact huv_ne (hu.trans hv.symm)
      rw [if_neg hnot0, zero_add]
      exact hF₁sc0 u v huv_ne (hmonor1 u v huv huv') huv'

end OMA.P_mo_398032_R1_H1

theorem OMA.solution : OMA.R_mo_398032_R1.H1 := by
  intro n P r₀ _ _ _ _ hr'
  rcases hr' with ⟨r', hr'⟩
  obtain ⟨t, F, hF0, hFt, hFstep, hFmono, hFsc1, _⟩ :=
    OMA.P_mo_398032_R1_H1.bubble_chain r' (OMA.P_mo_398032_R1_H1.invSet r₀ r').card r₀ rfl
  let L : ℕ → Equiv.Perm (Fin n) := fun m =>
    if m ≤ t then F m else F (2 * t - m)
  refine ⟨2 * t, L, ?_, ?_, ?_, ?_, ?_⟩
  · simp [L, hF0]
  · by_cases ht : t = 0
    · subst ht; simp [L, hF0]
    · have hnot : ¬ (2 * t ≤ t) := by omega
      simp [L, hnot, hF0]
  · intro m hm
    by_cases hmt : m < t
    · have h1 : L m = F m := if_pos (by omega)
      have h2 : L (m + 1) = F (m + 1) := if_pos (by omega)
      obtain ⟨i, j, hadj, hsw⟩ := hFstep m hmt
      refine ⟨i, j, ?_, ?_⟩
      · rw [h1]; exact hadj
      · rw [h1, h2]; exact hsw
    · let k : ℕ := 2 * t - 1 - m
      have hkt : k < t := by omega
      have h1 : L m = F (k + 1) := by
        by_cases hmeq : m = t
        · rw [hmeq]
          have hk1 : k + 1 = t := by omega
          simp [L, hk1]
        · have hnot : ¬ (m ≤ t) := by omega
          have heq : 2 * t - m = k + 1 := by omega
          simp [L, hnot, heq]
      have h2 : L (m + 1) = F k := by
        have hnot : ¬ (m + 1 ≤ t) := by omega
        have heq : 2 * t - (m + 1) = k := by omega
        simp [L, hnot, heq]
      obtain ⟨i, j, hadj, hsw⟩ := hFstep k hkt
      refine ⟨j, i, ?_, ?_⟩
      · rw [h1, hsw]
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hadj
      · rw [h1, h2, hsw]
        ext x
        simp only [Equiv.trans_apply, Equiv.swap_comm j i, Equiv.swap_apply_self]
  · intro u v huv
    let P_L : ℕ → Prop := fun m => L (m + 1) u ≠ L m u ∧ L (m + 1) v ≠ L m v
    let P_F : ℕ → Prop := fun m => F (m + 1) u ≠ F m u ∧ F (m + 1) v ≠ F m v
    let S1 : Finset ℕ := (Finset.range t).filter P_L
    let S2 : Finset ℕ := ((Finset.range (2 * t)).filter (fun m => t ≤ m)).filter P_L
    have hsplit : (Finset.range (2 * t)).filter P_L = S1 ∪ S2 := by
      ext m
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hm, hp⟩
        by_cases hmt : m < t
        · exact Or.inl ⟨hmt, hp⟩
        · exact Or.inr ⟨⟨hm, by omega⟩, hp⟩
      · rintro (⟨hm, hp⟩ | ⟨⟨hm, _⟩, hp⟩)
        · exact ⟨by omega, hp⟩
        · exact ⟨hm, hp⟩
    have hS1 : S1.card = swapCount F t u v := by
      unfold swapCount
      congr 1
      ext m
      simp only [S1, P_L, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hm, hp⟩
        have h1 : L m = F m := if_pos (by omega)
        have h2 : L (m + 1) = F (m + 1) := if_pos (by omega)
        rw [h1, h2] at hp
        exact ⟨hm, hp⟩
      · rintro ⟨hm, hp⟩
        have h1 : L m = F m := if_pos (by omega)
        have h2 : L (m + 1) = F (m + 1) := if_pos (by omega)
        refine ⟨hm, ?_⟩
        rw [h1, h2]
        exact hp
    have hS2 : S2.card ≤ swapCount F t u v := by
      unfold swapCount
      let f : ℕ → ℕ := fun m => 2 * t - 1 - m
      have hinj : Set.InjOn f (S2 : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
        dsimp only [f] at heq
        omega
      have hmaps : S2.image f ⊆ (Finset.range t).filter P_F := by
        intro k hk
        simp only [Finset.mem_image, S2, Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨m, ⟨⟨hm2, htm⟩, hp⟩, rfl⟩
        have hkt : f m < t := by dsimp only [f]; omega
        have h1 : L m = F (f m + 1) := by
          by_cases hmeq : m = t
          · rw [hmeq]
            have hf1 : f t + 1 = t := by dsimp only [f]; omega
            simp [L, hf1]
          · have hnot : ¬ (m ≤ t) := by omega
            have : 2 * t - m = f m + 1 := by dsimp only [f]; omega
            simp [L, hnot, this]
        have h2 : L (m + 1) = F (f m) := by
          have hnot : ¬ (m + 1 ≤ t) := by omega
          have : 2 * t - (m + 1) = f m := by dsimp only [f]; omega
          simp [L, hnot, this]
        simp only [P_L] at hp
        rw [h1, h2] at hp
        simp only [Finset.mem_filter, Finset.mem_range, P_F]
        exact ⟨hkt, hp.1.symm, hp.2.symm⟩
      calc
        S2.card = (S2.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range t).filter P_F).card := Finset.card_le_card hmaps
    have hsc_le : swapCount L (2 * t) u v ≤ S1.card + S2.card := by
      unfold swapCount
      change ((Finset.range (2 * t)).filter P_L).card ≤ S1.card + S2.card
      rw [hsplit]
      exact Finset.card_union_le S1 S2
    have h1 := hFsc1 u v huv
    omega
  · intro a b
    rw [hr' a b]
    constructor
    · rintro ⟨h0, h'⟩ m hm
      dsimp only [L]
      split_ifs with hmt
      · exact hFmono a b h0 h' m hmt
      · exact hFmono a b h0 h' (2 * t - m) (by omega)
    · intro hall
      have h0 := hall 0 (Nat.zero_le _)
      have ht := hall t (by omega)
      simp only [L, Nat.zero_le, ↓reduceIte, hF0, le_rfl, hFt] at h0 ht
      exact ⟨h0, ht⟩
