import OMAReductions.R_oeis_a320574_R1

-- Credit: the loss bound is the half-turn argument of @mathceo, read on an involution.

/- An involution realises each squared distance twice, once on a pair and once on its
mirror. Swapping two rows from distinct 2-cycles therefore erases at most three
distances. The identity is beaten by swapping the first two rows. What remains is a
finite range, the one-cycle involutions, and a four-distance gain for every involution
that has two or more 2-cycles. -/
namespace OMA.R_oeis_a320574_R1_H1_R1

open OMA.S_oeis_a320574

private lemma loss_pair_cover {α β : Type*} (D : α → α → β)
    (g : α → α) (x y : α) (c : β)
    (hg : Function.Involutive g)
    (hsym : ∀ a b, D a b = D b a)
    (hinv : ∀ a b, D (g a) (g b) = D a b)
    (hsep : ∀ a, (a = x ∨ a = y) → ¬ (g a = x ∨ g a = y))
    (hcover : ∀ a b, a ≠ b → D a b = c →
      (a = x ∨ a = y) ∨ (b = x ∨ b = y))
    (hreal : ∃ a b, a ≠ b ∧ D a b = c) :
    c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
  have hcross : D y (g x) = D x (g y) := by
    simpa only [hg x, hsym (g y) x] using (hinv y (g x)).symm
  have forward (a b : α) (hab : a ≠ b) (h : D a b = c)
      (ha : a = x ∨ a = y) :
      c = D x (g x) ∨ c = D y (g y) ∨ c = D x (g y) := by
    have hne : g a ≠ g b := by
      intro e
      apply hab
      simpa only [hg a, hg b] using congrArg g e
    have hgb := (hcover (g a) (g b) hne ((hinv a b).trans h)).resolve_left (hsep a ha)
    have hb : b = g x ∨ b = g y := by
      rcases hgb with hx | hy
      · exact Or.inl (by simpa only [hg b] using congrArg g hx)
      · exact Or.inr (by simpa only [hg b] using congrArg g hy)
    rcases ha with hx | hy <;> rcases hb with hbx | hby
    · exact Or.inl (by simpa only [hx, hbx] using h.symm)
    · exact Or.inr (Or.inr (by simpa only [hx, hby] using h.symm))
    · have hc : c = D y (g x) := by simpa only [hy, hbx] using h.symm
      exact Or.inr (Or.inr (hc.trans hcross))
    · exact Or.inr (Or.inl (by simpa only [hy, hby] using h.symm))
  obtain ⟨a, b, hab, h⟩ := hreal
  rcases hcover a b hab h with ha | hb
  · exact forward a b hab h ha
  · exact forward b a (Ne.symm hab) ((hsym b a).trans h) hb

private lemma sq_double_inj : Function.Injective (fun d : ℕ => 2 * (d : ℤ) ^ 2) := by
  intro a b h
  have hsq : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact_mod_cast h
  · have : (a : ℤ) = 0 ∧ (b : ℤ) = 0 := by omega
    exact_mod_cast this.1.trans this.2.symm

private lemma numD_id {n : ℕ} (hn : 0 < n) :
    numD n (1 : Equiv.Perm (Fin n)) = n - 1 := by
  classical
  unfold numD
  simp only [Equiv.Perm.one_apply]
  have him :
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((p.1 : ℤ) - p.2) ^ 2))
      = (Finset.Icc (1 : ℕ) (n - 1)).image (fun d : ℕ => 2 * (d : ℤ) ^ 2) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      refine ⟨(j : ℕ) - (i : ℕ), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hlt : (i : ℕ) < (j : ℕ) := by exact_mod_cast hij
        have hjs : (j : ℕ) < n := j.isLt
        omega
      · have hdist : ((i : ℤ) - (j : ℤ)) ^ 2 + ((i : ℤ) - (j : ℤ)) ^ 2
            = 2 * ((((j : ℕ) - (i : ℕ) : ℕ) : ℤ) ^ 2) := by
          have hle : (i : ℕ) ≤ (j : ℕ) := by exact_mod_cast le_of_lt hij
          have hsub : ((i : ℤ) - (j : ℤ)) = -((((j : ℕ) - (i : ℕ) : ℕ) : ℤ)) := by
            omega
          rw [hsub]
          ring
        exact hdist.symm
    · rintro ⟨d, hd, rfl⟩
      rw [Finset.mem_Icc] at hd
      let i : Fin n := ⟨0, hn⟩
      let j : Fin n := ⟨d, by omega⟩
      refine ⟨(i, j), ?_, ?_⟩
      · exact (by omega : (0 : ℕ) < d)
      · have hi : (i : ℤ) = 0 := by exact_mod_cast (rfl : (i : ℕ) = 0)
        have hj : (j : ℤ) = (d : ℤ) := by exact_mod_cast (rfl : (j : ℕ) = d)
        rw [hi, hj]
        ring
  rw [him, Finset.card_image_of_injective _ sq_double_inj, Nat.card_Icc]
  omega

private lemma id_swap_beats {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    numD n (1 : Equiv.Perm (Fin n)) <
      numD n (Equiv.swap (0 : Fin n) (1 : Fin n)) := by
  classical
  have hn1 : 1 < n := by omega
  let τ : Equiv.Perm (Fin n) := Equiv.swap 0 1
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hv : ((0 : Fin n) : ℕ) = ((1 : Fin n) : ℕ) :=
      congrArg (fun i : Fin n => (i : ℕ)) h
    rw [Fin.val_zero, Fin.val_one'] at hv
    rw [Nat.mod_eq_of_lt hn1] at hv
    exact Nat.zero_ne_one hv
  let odds : Finset ℤ :=
    (Finset.Icc (2 : ℕ) (n - 1)).image (fun k : ℕ => 2 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1)
  let evens : Finset ℤ :=
    (Finset.Icc (1 : ℕ) (n - 3)).image (fun d : ℕ => 2 * (d : ℤ) ^ 2)
  have hdisj : Disjoint odds evens := by
    rw [Finset.disjoint_left]
    intro z hzO hzE
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzO
    obtain ⟨d, _, hdEq⟩ := Finset.mem_image.mp hzE
    have hodd : Odd (2 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1) :=
      ⟨(k : ℤ) ^ 2 - k, by ring⟩
    have heven : Even (2 * (d : ℤ) ^ 2) := even_two_mul ((d : ℤ) ^ 2)
    rw [hdEq] at heven
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨t, ht⟩ := heven
    have : 2 * m + 1 = t + t := by rw [← hm, ht]
    omega
  have hinjO : Set.InjOn (fun k : ℕ => 2 * (k : ℤ) ^ 2 - 2 * (k : ℤ) + 1)
      (Finset.Icc (2 : ℕ) (n - 1)) := by
    intro a ha b hb h
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
    have he : 2 * (a : ℤ) ^ 2 - 2 * (a : ℤ) + 1 =
        2 * (b : ℤ) ^ 2 - 2 * (b : ℤ) + 1 := by exact_mod_cast h
    have hsq : (2 * (a : ℤ) - 1) ^ 2 = (2 * (b : ℤ) - 1) ^ 2 := by
      have ha' : (2 * (a : ℤ) - 1) ^ 2 =
          2 * (2 * (a : ℤ) ^ 2 - 2 * (a : ℤ) + 1) - 1 := by ring
      have hb' : (2 * (b : ℤ) - 1) ^ 2 =
          2 * (2 * (b : ℤ) ^ 2 - 2 * (b : ℤ) + 1) - 1 := by ring
      nlinarith [ha', hb', he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · omega
    · omega
  let colors := fun π : Equiv.Perm (Fin n) =>
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
      (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((π p.1 : ℤ) - π p.2) ^ 2)
  have hsub : odds ∪ evens ⊆ colors τ := by
    intro z hz
    rw [Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
      have hk' := Finset.mem_Icc.mp hk
      let j : Fin n := ⟨k, by omega⟩
      refine Finset.mem_image.mpr ⟨((0 : Fin n), j), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (by omega : (0 : ℕ) < k)
      · have hτ0 : τ 0 = 1 := by simp [τ]
        have hjv : (j : ℕ) = k := rfl
        have hj0 : j ≠ 0 := by
          intro h
          have : k = 0 := by
            have hv := congrArg (fun i : Fin n => (i : ℕ)) h
            rwa [hjv, Fin.val_zero] at hv
          omega
        have hj1 : j ≠ 1 := by
          intro h
          have : k = 1 := by
            have hv := congrArg (fun i : Fin n => (i : ℕ)) h
            rw [hjv, Fin.val_one', Nat.mod_eq_of_lt hn1] at hv
            exact hv
          omega
        have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj1
        have hjz : (j : ℤ) = (k : ℤ) := by exact_mod_cast hjv
        have h0z : ((0 : Fin n) : ℤ) = 0 := by exact_mod_cast (Fin.val_zero n)
        have h1z : ((1 : Fin n) : ℤ) = 1 := by
          have : ((1 : Fin n) : ℕ) = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt hn1]
          exact_mod_cast this
        rw [hτ0, hτj, h0z, h1z, hjz]
        ring
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      have hd' := Finset.mem_Icc.mp hd
      let i : Fin n := ⟨2, by omega⟩
      let j : Fin n := ⟨2 + d, by omega⟩
      refine Finset.mem_image.mpr ⟨(i, j), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (by omega : (2 : ℕ) < 2 + d)
      · have hiv : (i : ℕ) = 2 := rfl
        have hjv : (j : ℕ) = 2 + d := rfl
        have hi0 : i ≠ 0 := by
          intro h
          have hv := congrArg (fun t : Fin n => (t : ℕ)) h
          rw [hiv, Fin.val_zero] at hv
          omega
        have hi1 : i ≠ 1 := by
          intro h
          have hv := congrArg (fun t : Fin n => (t : ℕ)) h
          rw [hiv, Fin.val_one', Nat.mod_eq_of_lt hn1] at hv
          omega
        have hj0 : j ≠ 0 := by
          intro h
          have hv := congrArg (fun t : Fin n => (t : ℕ)) h
          rw [hjv, Fin.val_zero] at hv
          omega
        have hj1 : j ≠ 1 := by
          intro h
          have hv := congrArg (fun t : Fin n => (t : ℕ)) h
          rw [hjv, Fin.val_one', Nat.mod_eq_of_lt hn1] at hv
          omega
        have hτi : τ i = i := Equiv.swap_apply_of_ne_of_ne hi0 hi1
        have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj1
        have hiz : (i : ℤ) = 2 := by exact_mod_cast hiv
        have hjz : (j : ℤ) = 2 + (d : ℤ) := by
          have hv := congrArg (fun m : ℕ => (m : ℤ)) hjv
          rwa [Nat.cast_add] at hv
        rw [hτi, hτj, hiz, hjz]
        ring
  have hcard : (n - 2) + (n - 3) ≤ (colors τ).card := by
    have hle : (odds ∪ evens).card ≤ (colors τ).card := Finset.card_le_card hsub
    have hodd : odds.card = n - 2 := by
      simp only [odds]
      rw [Finset.card_image_of_injOn hinjO, Nat.card_Icc]
      omega
    have heven : evens.card = n - 3 := by
      simp only [evens]
      rw [Finset.card_image_of_injective _ sq_double_inj, Nat.card_Icc]
      omega
    rw [Finset.card_union_of_disjoint hdisj, hodd, heven] at hle
    exact hle
  have hid : numD n (1 : Equiv.Perm (Fin n)) = n - 1 := numD_id (by omega)
  have hgrow : n - 1 < (colors τ).card := by omega
  have hnum : numD n τ = (colors τ).card := rfl
  have hτeq : Equiv.swap (0 : Fin n) (1 : Fin n) = τ := rfl
  rw [hid, hτeq, hnum]
  exact hgrow

private lemma two_cycle_gain {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, σ (σ i) = i) (x y : Fin n)
    (hsep : ∀ i : Fin n, (i = x ∨ i = y) → ¬ (σ i = x ∨ σ i = y))
    (hfresh : 4 ≤
      (((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2) ^ 2 +
          ((((σ * Equiv.swap x y) p.1 : ℤ) - (σ * Equiv.swap x y) p.2) ^ 2))) \
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((σ p.1 : ℤ) - σ p.2) ^ 2))).card) :
    numD n σ < numD n (σ * Equiv.swap x y) := by
  classical
  let τ := σ * Equiv.swap x y
  let colors := fun π : Equiv.Perm (Fin n) =>
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
      (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((π p.1 : ℤ) - π p.2) ^ 2)
  let D := fun a b : Fin n => ((a : ℤ) - b) ^ 2 + ((σ a : ℤ) - σ b) ^ 2
  have hsym (a b : Fin n) : D a b = D b a := by dsimp [D]; ring
  have hinv (a b : Fin n) : D (σ a) (σ b) = D a b := by
    dsimp [D]
    rw [hσ a, hσ b]
    ring
  have lost : colors σ \ colors τ ⊆ {D x (σ x), D y (σ y), D x (σ y)} := by
    intro c hc
    obtain ⟨hc, hnc⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨⟨i, j⟩, hlt, he⟩ := Finset.mem_image.mp hc
    have hij : i < j := (Finset.mem_filter.mp hlt).2
    have keep (a b : Fin n) (hab : a < b) (eq : D a b = c) :
        (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      by_contra! bad
      apply hnc
      refine Finset.mem_image.mpr ⟨(a, b), by simp [hab], ?_⟩
      change ((a : ℤ) - b) ^ 2 +
        ((σ (Equiv.swap x y a) : ℤ) - σ (Equiv.swap x y b)) ^ 2 = c
      rw [Equiv.swap_apply_of_ne_of_ne bad.1.1 bad.1.2,
        Equiv.swap_apply_of_ne_of_ne bad.2.1 bad.2.2]
      exact eq
    have cover (a b : Fin n) (hab : a ≠ b) (eq : D a b = c) :
        (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact keep a b hlt eq
      · exact (keep b a hgt ((hsym b a).trans eq)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact loss_pair_cover D (⇑σ) x y c hσ hsym hinv hsep cover ⟨i, j, hij.ne, he⟩
  have loss : (colors σ \ colors τ).card ≤ 3 := by
    apply (Finset.card_le_card lost).trans
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  have hfresh' : 4 ≤ (colors τ \ colors σ).card := by
    simpa [colors, τ] using hfresh
  have ha := Finset.card_sdiff_add_card_inter (colors σ) (colors τ)
  have hb := Finset.card_sdiff_add_card_inter (colors τ) (colors σ)
  rw [Finset.inter_comm] at hb
  have hlt : (colors σ).card < (colors τ).card := by omega
  simpa [colors, numD, τ] using hlt

/-- Boards of size 4 through 11: every involution is beaten by some placement. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n < 12 → ∀ σ : Equiv.Perm (Fin n),
    σ⁻¹ = σ → ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

/-- One 2-cycle and every other point fixed. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    σ⁻¹ = σ →
      (∃ p q : Fin n, p ≠ q ∧ σ p = q ∧
        ∀ i : Fin n, i ≠ p → i ≠ q → σ i = i) →
        ∃ τ : Equiv.Perm (Fin n), numD n σ < numD n τ

/-- Two or more 2-cycles: some swap of one point from each creates at least four
new distances. The loss bound then makes the swap strictly richer. -/
def H3 : Prop :=
  ∀ n : ℕ, 12 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    σ⁻¹ = σ →
      (∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (σ i = x ∨ σ i = y))) →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (σ i = x ∨ σ i = y)) ∧
        let colors := fun π : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((π p.1 : ℤ) - π p.2) ^ 2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a320574_R1.H1 := by
  intro hSmall hOne hFresh n hn σ hopt hsym
  have hσi : ∀ i : Fin n, σ (σ i) = i := by
    intro i
    exact (congrArg (fun f : Equiv.Perm (Fin n) => f (σ i)) hsym.symm).trans
      (σ.symm_apply_apply i)
  have upper (τ : Equiv.Perm (Fin n)) : numD n τ ≤ numD n σ := by
    have hmax : numD n σ = maxD n := (Finset.mem_filter.mp hopt).2
    rw [hmax]
    exact Finset.le_sup (f := numD n) (Finset.mem_univ τ)
  by_cases hn12 : n < 12
  · obtain ⟨τ, hτ⟩ := hSmall n hn hn12 σ hsym
    exact (upper τ).not_gt hτ
  have hn12' : 12 ≤ n := by omega
  by_cases hid : ∀ i : Fin n, σ i = i
  · have : NeZero n := ⟨by omega⟩
    have hσ1 : σ = 1 := by
      refine Equiv.ext ?_
      intro i
      exact (hid i).trans (Equiv.Perm.one_apply i).symm
    have hlt := id_swap_beats (by omega : 5 ≤ n)
    rw [← hσ1] at hlt
    exact (upper _).not_gt hlt
  by_cases htwo : ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (σ i = x ∨ σ i = y))
  · obtain ⟨x, y, _, hsep, hgain⟩ := hFresh n hn12' σ hsym htwo
    exact (upper _).not_gt (two_cycle_gain σ hσi x y hsep (by simpa using hgain))
  · obtain ⟨i, hi⟩ := not_forall.mp hid
    have hcycle : ∃ p q : Fin n, p ≠ q ∧ σ p = q ∧
        ∀ j : Fin n, j ≠ p → j ≠ q → σ j = j := by
      refine ⟨i, σ i, Ne.symm hi, rfl, ?_⟩
      intro j hji hjσ
      by_contra hj
      apply htwo
      refine ⟨i, j, Ne.symm hji, ?_⟩
      intro a ha
      rcases ha with ha | ha
      · intro hbad
        rw [ha] at hbad
        rcases hbad with hbad | hbad
        · exact hi hbad
        · exact hjσ hbad.symm
      · intro hbad
        rw [ha] at hbad
        rcases hbad with hbad | hbad
        · apply hjσ
          have hfix : σ (σ j) = j := hσi j
          rw [hbad] at hfix
          exact hfix.symm
        · exact hj hbad
    obtain ⟨τ, hτ⟩ := hOne n hn12' σ hsym hcycle
    exact (upper τ).not_gt hτ

end OMA.R_oeis_a320574_R1_H1_R1
