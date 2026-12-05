import OMAReductions.R_wp_walescki_s_theorem_for_hypergraphs_R1

section
open Classical

private def waleckiBaseFn (m : ℕ) (j : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if j.val = 0 then ⟨2 * m, by omega⟩
  else if j.val % 2 = 1 then
    if j.val = 1 then ⟨0, by omega⟩
    else ⟨2 * m - j.val / 2, by omega⟩
  else ⟨j.val / 2, by omega⟩

private lemma waleckiBaseFn_inj (m : ℕ) : Function.Injective (waleckiBaseFn m) := by
  intro j1 j2 h
  unfold waleckiBaseFn at h
  split_ifs at h <;> (have hv := congrArg Fin.val h; apply Fin.ext; dsimp at hv; omega)

private noncomputable def waleckiBase (m : ℕ) : Equiv.Perm (Fin (2 * m + 1)) :=
  Equiv.ofBijective (waleckiBaseFn m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨waleckiBaseFn_inj m, rfl⟩)

private def rotFn (m : ℕ) (c : Fin m) (x : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if x.val = 2 * m then ⟨2 * m, by omega⟩
  else ⟨(x.val + c.val) % (2 * m), by have := Nat.mod_lt (x.val + c.val) (show 0 < 2 * m by have := c.isLt; omega); omega⟩

private lemma rotFn_inj (m : ℕ) (c : Fin m) : Function.Injective (rotFn m c) := by
  intro x1 x2 h
  unfold rotFn at h
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (h1.trans h2.symm)
  · have hv := congrArg Fin.val h; dsimp at hv
    have := Nat.mod_lt (x2.val + c.val) (show 0 < 2 * m by omega); omega
  · have hv := congrArg Fin.val h; dsimp at hv
    have := Nat.mod_lt (x1.val + c.val) (show 0 < 2 * m by omega); omega
  · have hv := congrArg Fin.val h; dsimp at hv
    apply Fin.ext
    have hmod1 : (x1.val + c.val) % (2 * m) = if x1.val + c.val < 2 * m then x1.val + c.val else x1.val + c.val - 2 * m := by
      split_ifs with hl
      · exact Nat.mod_eq_of_lt hl
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (x2.val + c.val) % (2 * m) = if x2.val + c.val < 2 * m then x2.val + c.val else x2.val + c.val - 2 * m := by
      split_ifs with hl
      · exact Nat.mod_eq_of_lt hl
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hmod2] at hv
    split_ifs at hv <;> omega

private noncomputable def rotPerm (m : ℕ) (c : Fin m) : Equiv.Perm (Fin (2 * m + 1)) :=
  Equiv.ofBijective (rotFn m c) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rotFn_inj m c, rfl⟩)

private lemma window_two_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    OMA.S_wp_walescki_s_theorem_for_hypergraphs.window 2 σ i =
      {σ i, σ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩} := by
  ext x
  simp only [OMA.S_wp_walescki_s_theorem_for_hypergraphs.window, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]⟩
    · exact ⟨1, rfl⟩

private lemma walecki_pair_prop (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m + 1)) :
    let u := waleckiBaseFn m i
    let v := waleckiBaseFn m ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    (u.val = 2 * m ∧ (v.val = 0 ∨ v.val = m)) ∨
    (v.val = 2 * m ∧ (u.val = 0 ∨ u.val = m)) ∨
    (u.val < 2 * m ∧ v.val < 2 * m ∧ ((u.val + v.val) % (2 * m) = 0 ∨ (u.val + v.val) % (2 * m) = 1)) := by
  dsimp only [waleckiBaseFn]
  by_cases hi0 : i.val = 0
  · left
    have hmod1 : 1 % (2 * m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have hm0 : m ≠ 0 := by omega
    have hm_pos : 0 < m := by omega
    simp [hi0, hmod1, hm0, hm_pos]
  · by_cases hi_last : i.val = 2 * m
    · right; left
      have h1 : (i.val + 1) % (2 * m + 1) = 0 := by rw [hi_last]; exact Nat.mod_self _
      have hpar : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      have hmod0 : (2 * m + 1) % (2 * m + 1) = 0 := Nat.mod_self _
      have hm0 : m ≠ 0 := by omega
      simp [hi_last, hi0, h1, hmod0, hpar, hdiv, hm0]
    · right; right
      have hnext : (i.val + 1) % (2 * m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext]
      by_cases hodd : i.val % 2 = 1
      · have hne0 : i.val + 1 ≠ 0 := by omega
        have heven : (i.val + 1) % 2 ≠ 1 := by omega
        by_cases hi1 : i.val = 1
        · simp only [if_neg hi0, if_pos hodd, if_pos hi1, if_neg hne0, if_neg heven]
          refine ⟨by omega, by omega, Or.inr ?_⟩
          have hd : (1 + 1) / 2 = 1 := rfl
          rw [hi1, hd, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        · simp only [if_neg hi0, if_pos hodd, if_neg hi1, if_neg hne0, if_neg heven]
          refine ⟨by omega, by omega, Or.inr ?_⟩
          have hsum : 2 * m - i.val / 2 + (i.val + 1) / 2 = 2 * m + 1 := by omega
          rw [hsum, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
      · have hne0 : i.val + 1 ≠ 0 := by omega
        have hodd' : (i.val + 1) % 2 = 1 := by omega
        have hne1 : i.val + 1 ≠ 1 := by omega
        simp only [if_neg hi0, if_neg hodd, if_neg hne0, if_pos hodd', if_neg hne1]
        refine ⟨by omega, by omega, Or.inl ?_⟩
        have hsum : i.val / 2 + (2 * m - (i.val + 1) / 2) = 2 * m := by omega
        rw [hsum, Nat.mod_self]

private lemma walecki_base_covers (m : ℕ) (hm : 1 ≤ m) (a b : Fin (2 * m + 1)) (hab : a ≠ b) :
    (a.val = 2 * m ∧ (b.val = 0 ∨ b.val = m)) ∨
    (b.val = 2 * m ∧ (a.val = 0 ∨ a.val = m)) ∨
    (a.val < 2 * m ∧ b.val < 2 * m ∧ ((a.val + b.val) % (2 * m) = 0 ∨ (a.val + b.val) % (2 * m) = 1)) →
    ({a, b} : Finset (Fin (2 * m + 1))) ∈
      OMA.S_wp_walescki_s_theorem_for_hypergraphs.tightCycleEdges 2 (waleckiBase m) := by
  intro h
  rw [OMA.S_wp_walescki_s_theorem_for_hypergraphs.tightCycleEdges, Finset.mem_image]
  have mk_win : ∀ (i : Fin (2 * m + 1)),
      ({waleckiBaseFn m i, waleckiBaseFn m ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩} :
        Finset (Fin (2 * m + 1))) = {a, b} →
      ∃ i : Fin (2 * m + 1), i ∈ Finset.univ ∧
        OMA.S_wp_walescki_s_theorem_for_hypergraphs.window 2 (waleckiBase m) i = {a, b} := by
    intro i heq
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [window_two_eq]
    exact heq
  rcases h with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩ | ⟨ha, hb, hs | hs⟩
  · apply mk_win ⟨0, by omega⟩
    have h0 : waleckiBaseFn m ⟨0, by omega⟩ = a := Fin.ext (by simp [waleckiBaseFn, ha])
    have h1 : waleckiBaseFn m ⟨(0 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = b := by
      apply Fin.ext
      have hm1 : (0 + 1) % (2 * m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [waleckiBaseFn, hm1, hb]
    rw [h0, h1]
  · apply mk_win ⟨2 * m, by omega⟩
    have h0 : waleckiBaseFn m ⟨2 * m, by omega⟩ = b := by
      apply Fin.ext
      have hne0 : 2 * m ≠ 0 := by omega
      have hpar : (2 * m) % 2 ≠ 1 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [waleckiBaseFn, hne0, hpar, hdiv, hb]
    have h1 : waleckiBaseFn m ⟨(2 * m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = a := by
      apply Fin.ext
      simp [waleckiBaseFn, Nat.mod_self, ha]
    rw [h0, h1, Finset.pair_comm]
  · apply mk_win ⟨0, by omega⟩
    have h0 : waleckiBaseFn m ⟨0, by omega⟩ = b := Fin.ext (by simp [waleckiBaseFn, hb])
    have h1 : waleckiBaseFn m ⟨(0 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = a := by
      apply Fin.ext
      have hm1 : (0 + 1) % (2 * m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp [waleckiBaseFn, hm1, ha]
    rw [h0, h1, Finset.pair_comm]
  · apply mk_win ⟨2 * m, by omega⟩
    have h0 : waleckiBaseFn m ⟨2 * m, by omega⟩ = a := by
      apply Fin.ext
      have hne0 : 2 * m ≠ 0 := by omega
      have hpar : (2 * m) % 2 ≠ 1 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp [waleckiBaseFn, hne0, hpar, hdiv, ha]
    have h1 : waleckiBaseFn m ⟨(2 * m + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = b := by
      apply Fin.ext
      simp [waleckiBaseFn, Nat.mod_self, hb]
    rw [h0, h1]
  · -- a + b ≡ 0 mod 2m, a ≠ b -> a + b = 2m, min(a, b) ∈ {1..m-1}
    have hsum : a.val + b.val = 2 * m := by
      have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hdm := Nat.div_add_mod (a.val + b.val) (2 * m)
      rw [hs] at hdm
      generalize (a.val + b.val) / (2 * m) = q at hdm
      rcases q with _ | _ | q
      · omega
      · omega
      · have ha := a.isLt; have hb := b.isLt; nlinarith
    by_cases hlt : a.val < b.val
    · apply mk_win ⟨2 * a.val, by omega⟩
      have h0 : waleckiBaseFn m ⟨2 * a.val, by omega⟩ = a := by
        apply Fin.ext
        have hne0 : 2 * a.val ≠ 0 := by omega
        have hpar : (2 * a.val) % 2 ≠ 1 := by omega
        simp [waleckiBaseFn, hne0, hpar, show (2 * a.val) / 2 = a.val by omega]
      have h1 : waleckiBaseFn m ⟨(2 * a.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = b := by
        apply Fin.ext
        have hmod : (2 * a.val + 1) % (2 * m + 1) = 2 * a.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [waleckiBaseFn, hmod]
        have hne0 : 2 * a.val + 1 ≠ 0 := by omega
        have hodd : (2 * a.val + 1) % 2 = 1 := by omega
        have hne1 : 2 * a.val + 1 ≠ 1 := by omega
        simp only [if_neg hne0, if_pos hodd, if_neg hne1]
        omega
      rw [h0, h1]
    · apply mk_win ⟨2 * b.val, by omega⟩
      have h0 : waleckiBaseFn m ⟨2 * b.val, by omega⟩ = b := by
        apply Fin.ext
        have hne0 : 2 * b.val ≠ 0 := by omega
        have hpar : (2 * b.val) % 2 ≠ 1 := by omega
        simp [waleckiBaseFn, hne0, hpar, show (2 * b.val) / 2 = b.val by omega]
      have h1 : waleckiBaseFn m ⟨(2 * b.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = a := by
        apply Fin.ext
        have hmod : (2 * b.val + 1) % (2 * m + 1) = 2 * b.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [waleckiBaseFn, hmod]
        have hne0 : 2 * b.val + 1 ≠ 0 := by omega
        have hodd : (2 * b.val + 1) % 2 = 1 := by omega
        have hne1 : 2 * b.val + 1 ≠ 1 := by omega
        simp only [if_neg hne0, if_pos hodd, if_neg hne1]
        omega
      rw [h0, h1, Finset.pair_comm]
  · -- a + b ≡ 1 mod 2m: either {0, 1} or a + b = 2m + 1 with one in {2..m} and one in {m+1..2m-1}
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hcases : (a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1) ∨ a.val + b.val = 2 * m + 1 := by
      have hdm := Nat.div_add_mod (a.val + b.val) (2 * m)
      rw [hs] at hdm
      generalize (a.val + b.val) / (2 * m) = q at hdm
      rcases q with _ | _ | q
      · omega
      · omega
      · have ha := a.isLt; have hb := b.isLt; nlinarith
    rcases hcases with ⟨ha0, hb1⟩ | ⟨hb0, ha1⟩ | hsum
    · apply mk_win ⟨1, by omega⟩
      have h0 : waleckiBaseFn m ⟨1, by omega⟩ = a := Fin.ext (by simp [waleckiBaseFn, ha0])
      have h1 : waleckiBaseFn m ⟨(1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = b := by
        apply Fin.ext
        have hmod : (1 + 1) % (2 * m + 1) = 2 := Nat.mod_eq_of_lt (by omega)
        simp [waleckiBaseFn, hmod, hb1]
      rw [h0, h1]
    · apply mk_win ⟨1, by omega⟩
      have h0 : waleckiBaseFn m ⟨1, by omega⟩ = b := Fin.ext (by simp [waleckiBaseFn, hb0])
      have h1 : waleckiBaseFn m ⟨(1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = a := by
        apply Fin.ext
        have hmod : (1 + 1) % (2 * m + 1) = 2 := Nat.mod_eq_of_lt (by omega)
        simp [waleckiBaseFn, hmod, ha1]
      rw [h0, h1, Finset.pair_comm]
    · by_cases hlt : b.val ≤ m
      · -- b ∈ {2..m}, a = 2m + 1 - b ∈ {m+1..2m-1}, take i = 2 * b - 1
        apply mk_win ⟨2 * b.val - 1, by omega⟩
        have h0 : waleckiBaseFn m ⟨2 * b.val - 1, by omega⟩ = a := by
          apply Fin.ext
          have hne0 : 2 * b.val - 1 ≠ 0 := by omega
          have hodd : (2 * b.val - 1) % 2 = 1 := by omega
          have hne1 : 2 * b.val - 1 ≠ 1 := by omega
          simp only [waleckiBaseFn, if_neg hne0, if_pos hodd, if_neg hne1]
          omega
        have h1 : waleckiBaseFn m ⟨(2 * b.val - 1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = b := by
          apply Fin.ext
          have hmod : (2 * b.val - 1 + 1) % (2 * m + 1) = 2 * b.val := by
            rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          simp only [waleckiBaseFn, hmod]
          have hne0 : 2 * b.val ≠ 0 := by omega
          have hpar : (2 * b.val) % 2 ≠ 1 := by omega
          simp only [if_neg hne0, if_neg hpar]
          omega
        rw [h0, h1]
      · -- a ∈ {2..m}, b = 2m + 1 - a ∈ {m+1..2m-1}, take i = 2 * a - 1
        apply mk_win ⟨2 * a.val - 1, by omega⟩
        have h0 : waleckiBaseFn m ⟨2 * a.val - 1, by omega⟩ = b := by
          apply Fin.ext
          have hne0 : 2 * a.val - 1 ≠ 0 := by omega
          have hodd : (2 * a.val - 1) % 2 = 1 := by omega
          have hne1 : 2 * a.val - 1 ≠ 1 := by omega
          simp only [waleckiBaseFn, if_neg hne0, if_pos hodd, if_neg hne1]
          omega
        have h1 : waleckiBaseFn m ⟨(2 * a.val - 1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ = a := by
          apply Fin.ext
          have hmod : (2 * a.val - 1 + 1) % (2 * m + 1) = 2 * a.val := by
            rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          simp only [waleckiBaseFn, hmod]
          have hne0 : 2 * a.val ≠ 0 := by omega
          have hpar : (2 * a.val) % 2 ≠ 1 := by omega
          simp only [if_neg hne0, if_neg hpar]
          omega
        rw [h0, h1, Finset.pair_comm]

theorem OMA.solution : OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1.H1 := by
  intro n hn hdvd
  have hodd : n % 2 = 1 := by
    obtain ⟨q, hq⟩ := hdvd
    have hch : n * (n - 1) = 2 * n.choose 2 := by
      have := Nat.choose_two_right n
      have h2 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    have hmul : n * (n - 1) = n * (2 * q) := by rw [hch, hq]; ring
    have hsub : n - 1 = 2 * q := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hmul
    omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have hm : 1 ≤ m := by omega
  let σ : Fin m → Equiv.Perm (Fin (2 * m + 1)) := fun c => (waleckiBase m).trans (rotPerm m c)
  refine ⟨m, σ, fun s hs => ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  -- Helper: characterise when {x, y} ∈ tightCycleEdges 2 (σ c)
  have hmem_iff : ∀ c : Fin m,
      ({x, y} : Finset (Fin (2 * m + 1))) ∈
        OMA.S_wp_walescki_s_theorem_for_hypergraphs.tightCycleEdges 2 (σ c) ↔
      ((x.val = 2 * m ∧ y.val % m = c.val) ∨
       (y.val = 2 * m ∧ x.val % m = c.val) ∨
       (x.val < 2 * m ∧ y.val < 2 * m ∧ ((x.val + y.val) % (2 * m)) / 2 = c.val)) := by
    intro c
    have hrot_img : ∀ i : Fin (2 * m + 1),
        OMA.S_wp_walescki_s_theorem_for_hypergraphs.window 2 (σ c) i =
        (OMA.S_wp_walescki_s_theorem_for_hypergraphs.window 2 (waleckiBase m) i).image (rotPerm m c) := by
      intro i
      rw [window_two_eq, window_two_eq, Finset.image_insert, Finset.image_singleton]
      rfl
    constructor
    · intro hmem
      rw [OMA.S_wp_walescki_s_theorem_for_hypergraphs.tightCycleEdges, Finset.mem_image] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      rw [window_two_eq] at hi
      let u := waleckiBaseFn m i
      let v := waleckiBaseFn m ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hpair : ({rotFn m c u, rotFn m c v} : Finset (Fin (2 * m + 1))) = {x, y} := hi
      have hcases : (rotFn m c u = x ∧ rotFn m c v = y) ∨ (rotFn m c u = y ∧ rotFn m c v = x) := by
        have hx : x ∈ ({rotFn m c u, rotFn m c v} : Finset (Fin (2 * m + 1))) := hpair ▸ by simp
        have hy : y ∈ ({rotFn m c u, rotFn m c v} : Finset (Fin (2 * m + 1))) := hpair ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
        · exact absurd (hx1.trans hy1.symm) hxy
        · left; exact ⟨hx1.symm, hy2.symm⟩
        · right; exact ⟨hy1.symm, hx2.symm⟩
        · exact absurd (hx2.trans hy2.symm) hxy
      have hp := walecki_pair_prop m hm i
      have hrot_val : ∀ z : Fin (2 * m + 1),
          (z.val = 2 * m → (rotFn m c z).val = 2 * m) ∧
          (z.val < 2 * m → (rotFn m c z).val = (z.val + c.val) % (2 * m)) := by
        intro z
        constructor
        · intro hz; simp [rotFn, hz]
        · intro hz; simp [rotFn, show z.val ≠ 2 * m by omega]
      have hc := c.isLt
      rcases hcases with ⟨hx_eq, hy_eq⟩ | ⟨hy_eq, hx_eq⟩
      · rcases hp with ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩ | ⟨hu, hv, hs | hs⟩
        · left
          refine ⟨by rw [← hx_eq, (hrot_val u).1 hu], ?_⟩
          rw [← hy_eq, (hrot_val v).2 (by omega), hv, zero_add, Nat.mod_eq_of_lt (show c.val < 2 * m by omega)]
          exact Nat.mod_eq_of_lt c.isLt
        · left
          refine ⟨by rw [← hx_eq, (hrot_val u).1 hu], ?_⟩
          rw [← hy_eq, (hrot_val v).2 (by omega), hv, Nat.mod_eq_of_lt (show m + c.val < 2 * m by omega), Nat.add_mod_left]
          exact Nat.mod_eq_of_lt c.isLt
        · right; left
          refine ⟨by rw [← hy_eq, (hrot_val v).1 hv], ?_⟩
          rw [← hx_eq, (hrot_val u).2 (by omega), hu, zero_add, Nat.mod_eq_of_lt (show c.val < 2 * m by omega)]
          exact Nat.mod_eq_of_lt c.isLt
        · right; left
          refine ⟨by rw [← hy_eq, (hrot_val v).1 hv], ?_⟩
          rw [← hx_eq, (hrot_val u).2 (by omega), hu, Nat.mod_eq_of_lt (show m + c.val < 2 * m by omega), Nat.add_mod_left]
          exact Nat.mod_eq_of_lt c.isLt
        · right; right
          have hx' : x.val = (u.val + c.val) % (2 * m) := by rw [← hx_eq, (hrot_val u).2 hu]
          have hy' : y.val = (v.val + c.val) % (2 * m) := by rw [← hy_eq, (hrot_val v).2 hv]
          refine ⟨by rw [hx']; exact Nat.mod_lt _ (by omega),
                  by rw [hy']; exact Nat.mod_lt _ (by omega), ?_⟩
          have hsum : (x.val + y.val) % (2 * m) = 2 * c.val := by
            rw [hx', hy', Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
              show u.val + c.val + (v.val + c.val) = (u.val + v.val) + 2 * c.val by ring,
              Nat.add_mod, hs, zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
          rw [hsum]; omega
        · right; right
          have hx' : x.val = (u.val + c.val) % (2 * m) := by rw [← hx_eq, (hrot_val u).2 hu]
          have hy' : y.val = (v.val + c.val) % (2 * m) := by rw [← hy_eq, (hrot_val v).2 hv]
          refine ⟨by rw [hx']; exact Nat.mod_lt _ (by omega),
                  by rw [hy']; exact Nat.mod_lt _ (by omega), ?_⟩
          have hsum : (x.val + y.val) % (2 * m) = 2 * c.val + 1 := by
            rw [hx', hy', Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
              show u.val + c.val + (v.val + c.val) = (u.val + v.val) + 2 * c.val by ring,
              Nat.add_mod, hs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm 1 (2 * c.val)]
            exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
          rw [hsum]; omega
      · rcases hp with ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩ | ⟨hu, hv, hs | hs⟩
        · right; left
          refine ⟨by rw [← hy_eq, (hrot_val u).1 hu], ?_⟩
          rw [← hx_eq, (hrot_val v).2 (by omega), hv, zero_add, Nat.mod_eq_of_lt (show c.val < 2 * m by omega)]
          exact Nat.mod_eq_of_lt c.isLt
        · right; left
          refine ⟨by rw [← hy_eq, (hrot_val u).1 hu], ?_⟩
          rw [← hx_eq, (hrot_val v).2 (by omega), hv, Nat.mod_eq_of_lt (show m + c.val < 2 * m by omega), Nat.add_mod_left]
          exact Nat.mod_eq_of_lt c.isLt
        · left
          refine ⟨by rw [← hx_eq, (hrot_val v).1 hv], ?_⟩
          rw [← hy_eq, (hrot_val u).2 (by omega), hu, zero_add, Nat.mod_eq_of_lt (show c.val < 2 * m by omega)]
          exact Nat.mod_eq_of_lt c.isLt
        · left
          refine ⟨by rw [← hx_eq, (hrot_val v).1 hv], ?_⟩
          rw [← hy_eq, (hrot_val u).2 (by omega), hu, Nat.mod_eq_of_lt (show m + c.val < 2 * m by omega), Nat.add_mod_left]
          exact Nat.mod_eq_of_lt c.isLt
        · right; right
          have hx' : x.val = (v.val + c.val) % (2 * m) := by rw [← hx_eq, (hrot_val v).2 hv]
          have hy' : y.val = (u.val + c.val) % (2 * m) := by rw [← hy_eq, (hrot_val u).2 hu]
          refine ⟨by rw [hx']; exact Nat.mod_lt _ (by omega),
                  by rw [hy']; exact Nat.mod_lt _ (by omega), ?_⟩
          have hsum : (x.val + y.val) % (2 * m) = 2 * c.val := by
            rw [hx', hy', Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
              show v.val + c.val + (u.val + c.val) = (u.val + v.val) + 2 * c.val by ring,
              Nat.add_mod, hs, zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
          rw [hsum]; omega
        · right; right
          have hx' : x.val = (v.val + c.val) % (2 * m) := by rw [← hx_eq, (hrot_val v).2 hv]
          have hy' : y.val = (u.val + c.val) % (2 * m) := by rw [← hy_eq, (hrot_val u).2 hu]
          refine ⟨by rw [hx']; exact Nat.mod_lt _ (by omega),
                  by rw [hy']; exact Nat.mod_lt _ (by omega), ?_⟩
          have hsum : (x.val + y.val) % (2 * m) = 2 * c.val + 1 := by
            rw [hx', hy', Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
              show v.val + c.val + (u.val + c.val) = (u.val + v.val) + 2 * c.val by ring,
              Nat.add_mod, hs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm 1 (2 * c.val)]
            exact Nat.mod_eq_of_lt (by have := c.isLt; omega)
          rw [hsum]; omega
    · intro hcond
      let a : Fin (2 * m + 1) := (rotPerm m c).symm x
      let b : Fin (2 * m + 1) := (rotPerm m c).symm y
      have hab : a ≠ b := fun h => hxy ((rotPerm m c).symm.injective h)
      have ha_rot : rotFn m c a = x := (rotPerm m c).apply_symm_apply x
      have hb_rot : rotFn m c b = y := (rotPerm m c).apply_symm_apply y
      have hbase_cond :
          (a.val = 2 * m ∧ (b.val = 0 ∨ b.val = m)) ∨
          (b.val = 2 * m ∧ (a.val = 0 ∨ a.val = m)) ∨
          (a.val < 2 * m ∧ b.val < 2 * m ∧ ((a.val + b.val) % (2 * m) = 0 ∨ (a.val + b.val) % (2 * m) = 1)) := by
        have ha_spec : (x.val = 2 * m ↔ a.val = 2 * m) ∧
            (a.val < 2 * m → x.val = (a.val + c.val) % (2 * m)) := by
          have hv := congrArg Fin.val ha_rot
          dsimp [rotFn] at hv
          split_ifs at hv with ha2m
          · simp only [Fin.val_mk] at hv
            exact ⟨⟨fun _ => ha2m, fun _ => hv.symm⟩, fun h => by omega⟩
          · simp only [Fin.val_mk] at hv
            have hlt := Nat.mod_lt (a.val + c.val) (show 0 < 2 * m by omega)
            exact ⟨⟨fun hx => by omega, fun ha => absurd ha ha2m⟩, fun _ => hv.symm⟩
        have hb_spec : (y.val = 2 * m ↔ b.val = 2 * m) ∧
            (b.val < 2 * m → y.val = (b.val + c.val) % (2 * m)) := by
          have hv := congrArg Fin.val hb_rot
          dsimp [rotFn] at hv
          split_ifs at hv with hb2m
          · simp only [Fin.val_mk] at hv
            exact ⟨⟨fun _ => hb2m, fun _ => hv.symm⟩, fun h => by omega⟩
          · simp only [Fin.val_mk] at hv
            have hlt := Nat.mod_lt (b.val + c.val) (show 0 < 2 * m by omega)
            exact ⟨⟨fun hy => by omega, fun hb => absurd hb hb2m⟩, fun _ => hv.symm⟩
        have hmod_cancel : ∀ {u v k : ℕ}, v < k → (u + v) % k = v → u % k = 0 := by
          intro u v k hvk huv
          have h1 : (u % k + v) % k = v := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact huv
          have hult : u % k < k := Nat.mod_lt u (by omega)
          by_cases hsum : u % k + v < k
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have h2 : (u % k + v) % k = u % k + v - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        have hmod_one : ∀ {u v k : ℕ}, v + 1 < k → (u + v) % k = v + 1 → u % k = 1 := by
          intro u v k hvk huv
          have h1 : (u % k + v) % k = v + 1 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact huv
          have hult : u % k < k := Nat.mod_lt u (by omega)
          by_cases hsum : u % k + v < k
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have h2 : (u % k + v) % k = u % k + v - k := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        rcases hcond with ⟨hx, hyc⟩ | ⟨hy, hxc⟩ | ⟨hx, hy, hdiv⟩
        · left
          have ha2 : a.val = 2 * m := ha_spec.1.mp hx
          have hb_lt : b.val < 2 * m := by
            have : b.val ≠ 2 * m := fun h => hxy (Fin.ext (hx.trans (hb_spec.1.mpr h).symm))
            have hb_islt := b.isLt
            omega
          have hy_eq : y.val = (b.val + c.val) % (2 * m) := hb_spec.2 hb_lt
          refine ⟨ha2, ?_⟩
          have hbm : (b.val + c.val) % m = c.val := by
            have := congrArg (· % m) hy_eq
            rw [hyc] at this
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)] at this
            exact this.symm
          have hbm0 : b.val % m = 0 := hmod_cancel c.isLt hbm
          have hq := Nat.div_add_mod b.val m
          have hqlt : b.val / m < 2 := Nat.div_lt_of_lt_mul (by omega)
          interval_cases (b.val / m) <;> omega
        · right; left
          have hb2 : b.val = 2 * m := hb_spec.1.mp hy
          have ha_lt : a.val < 2 * m := by
            have : a.val ≠ 2 * m := fun h => hxy (Fin.ext ((ha_spec.1.mpr h).trans hy.symm))
            have ha_islt := a.isLt
            omega
          have hx_eq : x.val = (a.val + c.val) % (2 * m) := ha_spec.2 ha_lt
          refine ⟨hb2, ?_⟩
          have ham : (a.val + c.val) % m = c.val := by
            have := congrArg (· % m) hx_eq
            rw [hxc] at this
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)] at this
            exact this.symm
          have ham0 : a.val % m = 0 := hmod_cancel c.isLt ham
          have hq := Nat.div_add_mod a.val m
          have hqlt : a.val / m < 2 := Nat.div_lt_of_lt_mul (by omega)
          interval_cases (a.val / m) <;> omega
        · right; right
          have ha_lt : a.val < 2 * m := by
            have : a.val ≠ 2 * m := fun h => by have := ha_spec.1.mpr h; omega
            have ha_islt := a.isLt
            omega
          have hb_lt : b.val < 2 * m := by
            have : b.val ≠ 2 * m := fun h => by have := hb_spec.1.mpr h; omega
            have hb_islt := b.isLt
            omega
          have hx_eq := ha_spec.2 ha_lt
          have hy_eq := hb_spec.2 hb_lt
          refine ⟨ha_lt, hb_lt, ?_⟩
          have hxy_mod : (x.val + y.val) % (2 * m) = (a.val + b.val + 2 * c.val) % (2 * m) := by
            rw [hx_eq, hy_eq, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; ring
          have hc_lt := c.isLt
          have h2c : (a.val + b.val + 2 * c.val) % (2 * m) = 2 * c.val ∨
              (a.val + b.val + 2 * c.val) % (2 * m) = 2 * c.val + 1 := by
            rw [← hxy_mod]; omega
          rcases h2c with h0 | h1
          · left
            exact hmod_cancel (by omega : 2 * c.val < 2 * m) h0
          · right
            exact hmod_one (by omega : 2 * c.val + 1 < 2 * m) h1
      have hbase_mem := walecki_base_covers m hm a b hab hbase_cond
      rw [OMA.S_wp_walescki_s_theorem_for_hypergraphs.tightCycleEdges, Finset.mem_image] at hbase_mem ⊢
      obtain ⟨i, _, hi⟩ := hbase_mem
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [hrot_img i, hi, Finset.image_insert, Finset.image_singleton]
      change ({rotFn m c a, rotFn m c b} : Finset (Fin (2 * m + 1))) = {x, y}
      rw [ha_rot, hb_rot]
  -- Now exhibit the unique cycle c
  by_cases hx2 : x.val = 2 * m
  · have hy2 : y.val < 2 * m := by
      have : y.val ≠ 2 * m := fun h => hxy (Fin.ext (hx2.trans h.symm))
      omega
    refine ⟨⟨y.val % m, Nat.mod_lt _ (by omega)⟩, (hmem_iff _).mpr (Or.inl ⟨hx2, rfl⟩), ?_⟩
    intro c hc
    rcases (hmem_iff c).mp hc with ⟨_, h⟩ | ⟨hy, _⟩ | ⟨hx, _, _⟩
    · exact Fin.ext h.symm
    · omega
    · omega
  · by_cases hy2 : y.val = 2 * m
    · have hx_lt : x.val < 2 * m := by omega
      refine ⟨⟨x.val % m, Nat.mod_lt _ (by omega)⟩, (hmem_iff _).mpr (Or.inr (Or.inl ⟨hy2, rfl⟩)), ?_⟩
      intro c hc
      rcases (hmem_iff c).mp hc with ⟨hx, _⟩ | ⟨_, h⟩ | ⟨_, hy, _⟩
      · omega
      · exact Fin.ext h.symm
      · omega
    · have hx_lt : x.val < 2 * m := by omega
      have hy_lt : y.val < 2 * m := by omega
      have hc_lt : ((x.val + y.val) % (2 * m)) / 2 < m := by
        have := Nat.mod_lt (x.val + y.val) (show 0 < 2 * m by omega)
        omega
      refine ⟨⟨((x.val + y.val) % (2 * m)) / 2, hc_lt⟩,
        (hmem_iff _).mpr (Or.inr (Or.inr ⟨hx_lt, hy_lt, rfl⟩)), ?_⟩
      intro c hc
      rcases (hmem_iff c).mp hc with ⟨hx, _⟩ | ⟨hy, _⟩ | ⟨_, _, h⟩
      · omega
      · omega
      · exact Fin.ext h.symm

end
