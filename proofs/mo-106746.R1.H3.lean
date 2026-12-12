import OMAReductions.R_mo_106746_R1

/-!
# Proof of mo-106746.R1.H3 (Orientable genus upper bound for Johnson graphs)

We prove that for `k ≤ n` and `t = min k (n - k) > 0`,
`genus n k + n.choose (t - 1) ≤ n.choose (t - 1) * orientableGenus (⊤ : SimpleGraph (Fin (n - t + 1))) + (t - 1) * n.choose t + 1`.

Proof architecture:
1. **Permutation cycle-count engine**: `cyc π = Nat.card (Quotient (SameCycle.setoid π))`.
   Multiplying by a transposition `(x y)` decreases `cyc` by `1` if `x, y` are in different
   cycles, and increases `cyc` by `1` if `x, y` are in the same cycle. This yields both the
   sign-parity formula `sign π = (-1) ^ (card α - cyc π)` and the Euler inequality
   `faces G r + |V| ≤ 2 + |D| / 2` for any connected graph `G` via the invariant
   `cyc (r * σ_S) + |V| ≤ 2 * comp(S) + |S|` by induction on `S ⊆ G.edgeFinset`.
2. **Complement symmetry**: `S ↦ univ \ S` gives `johnson n k ≃g johnson n (n - k)`, reducing
   to `t` with `0 < t` and `2 * t ≤ n`.
3. **Edge-disjoint clique decomposition and vertex splicing**: Every dart `(S, T)` of
   `johnson n t` uniquely determines its `(t - 1)`-subset `C = S ∩ T`, giving a dart bijection
   `(johnson n t).Dart ≃ B × (⊤ : SimpleGraph (Fin (n - t + 1))).Dart` commuting with
   `reverseDart`. Starting from the product of `b = n.choose (t - 1)` optimal rotation systems
   on `K_{n - t + 1}`, splicing the `t` disjoint cycles at each of the `v = n.choose t` vertices
   uses `(t - 1) * v` transpositions. Each transposition decreases `faces` by at most `1`, so
   `faces ≥ b * faces₀ - (t - 1) * v`, and Euler's equation together with
   `b * (n - t + 1) = t * v` yields the exact bound.
-/

open OMA.S_mo_106746 SimpleGraph Finset Equiv.Perm

namespace MO106746H3

section PermCycles

noncomputable def cyc {α : Type*} (π : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π))

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (π σ : Equiv.Perm α) :
    e.permCongr (π * σ) = e.permCongr π * e.permCongr σ := by
  refine Equiv.ext fun b => ?_
  simp [Equiv.permCongr_apply]

private lemma permCongr_inv {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) :
    e.permCongr π⁻¹ = (e.permCongr π)⁻¹ := by
  refine Equiv.ext fun b => ?_
  rfl

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (n : ℕ) :
    e.permCongr (π ^ n) = (e.permCongr π) ^ n := by
  induction n with
  | zero =>
    refine Equiv.ext fun b => ?_
    simp [Equiv.permCongr_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, permCongr_mul, ih]

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (k : ℤ) :
    e.permCongr (π ^ k) = (e.permCongr π) ^ k := by
  cases k with
  | ofNat n => simpa using permCongr_pow e π n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [permCongr_inv, permCongr_pow]

private lemma cyc_congr {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) :
    cyc (e.permCongr π) = cyc π := by
  unfold cyc
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quotient.lift (fun b => Quotient.mk (SameCycle.setoid π) (e.symm b)) ?_) ⟨?_, ?_⟩
  · intro b₁ b₂ h
    apply Quotient.sound
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have hpow : ((e.permCongr π) ^ k) b₁ = e ((π ^ k) (e.symm b₁)) := by
      rw [← permCongr_zpow e π k]; rfl
    rw [hpow] at hk
    exact e.injective (by simpa using hk)
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h b₁ =>
      induction q₂ using Quotient.inductionOn with
      | h b₂ =>
        apply Quotient.sound
        obtain ⟨k, hk⟩ := Quotient.exact h
        refine ⟨k, ?_⟩
        rw [← permCongr_zpow e π k]
        show e ((π ^ k) (e.symm b₁)) = b₂
        rw [hk, e.apply_symm_apply]
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      refine ⟨Quotient.mk _ (e a), ?_⟩
      simp

private lemma cyc_id {α : Type*} [Fintype α] : cyc (1 : Equiv.Perm α) = Fintype.card α := by
  unfold cyc
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.lift id ?_) ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨k, hk⟩ := h
    simpa using hk
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b =>
        have : a = b := h
        subst this; rfl
  · intro a
    exact ⟨Quotient.mk _ a, rfl⟩

private lemma sameCycle_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (hnot : ¬ π.SameCycle x y) (a b : α) :
    (Equiv.swap x y * π).SameCycle a b ↔
      π.SameCycle a b ∨ (π.SameCycle a x ∧ π.SameCycle b y) ∨ (π.SameCycle a y ∧ π.SameCycle b x) := by
  classical
  let π' := Equiv.swap x y * π
  have hstep_imp : ∀ u : α,
      π.SameCycle u (π' u) ∨ (π.SameCycle u x ∧ π.SameCycle (π' u) y) ∨
        (π.SameCycle u y ∧ π.SameCycle (π' u) x) := by
    intro u
    by_cases hux : π u = x
    · right; left
      refine ⟨⟨1, by simpa using hux⟩, ?_⟩
      have : π' u = y := by simp [π', hux]
      rw [this]
    · by_cases huy : π u = y
      · right; right
        refine ⟨⟨1, by simpa using huy⟩, ?_⟩
        have : π' u = x := by simp [π', huy]
        rw [this]
      · left
        have : π' u = π u := by
          simp [π', Equiv.swap_apply_of_ne_of_ne hux huy]
        rw [this]
        exact ⟨1, rfl⟩
  have hrel_equiv : Equivalence (fun u v : α =>
      π.SameCycle u v ∨ (π.SameCycle u x ∧ π.SameCycle v y) ∨ (π.SameCycle u y ∧ π.SameCycle v x)) := by
    refine ⟨fun u => Or.inl (SameCycle.refl π u), ?_, ?_⟩
    · rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · rintro u v w (h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) (h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩)
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h2a, h2b⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
      · exact (hnot (h2a.symm.trans h1b)).elim
      · exact Or.inl (h1a.trans h2b.symm)
      · exact Or.inr (Or.inr ⟨h1a, h2.symm.trans h1b⟩)
      · exact Or.inl (h1a.trans h2b.symm)
      · exact (hnot (h1b.symm.trans h2a)).elim
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h
    induction k using Int.induction_on with
    | zero => exact Or.inl (SameCycle.refl π a)
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_apply]
      exact hrel_equiv.trans ih (hstep_imp _)
    | pred n ih =>
      have hback := hstep_imp ((π' ^ (-(n : ℤ) - 1)) a)
      have heq : π' ((π' ^ (-(n : ℤ) - 1)) a) = (π' ^ (-(n : ℤ))) a := by
        rw [← mul_apply, ← zpow_one_add, add_sub_cancel]
      rw [heq] at hback
      exact hrel_equiv.trans ih (hrel_equiv.symm hback)
  · have hxy_same : π'.SameCycle x y := by
      have h1 : π' (π⁻¹ x) = y := by simp [π']
      have h2 : π'.SameCycle (π⁻¹ x) y := ⟨1, by simpa using h1⟩
      have hwalk : ∀ m : ℕ, (∀ j < m, (π ^ j) x ≠ π⁻¹ x) → (π' ^ m) x = (π ^ m) x := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hne
          have hprev : (π' ^ m) x = (π ^ m) x := ih (fun j hj => hne j (by omega))
          rw [pow_succ', mul_apply, hprev, pow_succ', mul_apply]
          have hne_x : π ((π ^ m) x) ≠ x := by
            intro hx
            have : (π ^ m) x = π⁻¹ x :=
              (π.symm_apply_apply ((π ^ m) x)).symm.trans (congrArg (fun z => π⁻¹ z) hx)
            exact hne m (Nat.lt_succ_self m) this
          have hne_y : π ((π ^ m) x) ≠ y := by
            intro hy
            exact hnot ⟨(m + 1 : ℕ), by rw [zpow_natCast, pow_succ', mul_apply, hy]⟩
          exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
      have hex : ∃ m : ℕ, (π ^ m) x = π⁻¹ x := by
        have hpos : 0 < orderOf π := orderOf_pos π
        refine ⟨orderOf π - 1, ?_⟩
        apply π.injective
        rw [show π (π⁻¹ x) = x from π.apply_symm_apply x, ← mul_apply, ← pow_succ',
          Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_apply]
      let m := Nat.find hex
      have hm_spec : (π ^ m) x = π⁻¹ x := Nat.find_spec hex
      have hm_min : ∀ j < m, (π ^ j) x ≠ π⁻¹ x := fun j hj => Nat.find_min hex hj
      have hxm : (π' ^ m) x = π⁻¹ x := (hwalk m hm_min).trans hm_spec
      have hsc_x : π'.SameCycle x (π⁻¹ x) := ⟨m, by rw [zpow_natCast]; exact hxm⟩
      exact hsc_x.trans h2
    have hpi_imp : ∀ u : α, π'.SameCycle u (π u) := by
      intro u
      by_cases hux : π u = x
      · have h1 : π' u = y := by simp [π', hux]
        have hsc1 : π'.SameCycle u y := ⟨1, by simpa using h1⟩
        rw [hux]
        exact hsc1.trans hxy_same.symm
      · by_cases huy : π u = y
        · have h1 : π' u = x := by simp [π', huy]
          have hsc1 : π'.SameCycle u x := ⟨1, by simpa using h1⟩
          rw [huy]
          exact hsc1.trans hxy_same
        · refine ⟨1, ?_⟩
          simp [π', Equiv.swap_apply_of_ne_of_ne hux huy]
    have hsc_imp : ∀ u v : α, π.SameCycle u v → π'.SameCycle u v := by
      intro u v h
      obtain ⟨k, rfl⟩ := h
      induction k using Int.induction_on with
      | zero => exact SameCycle.refl π' u
      | succ n ih =>
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_apply]
        exact ih.trans (hpi_imp _)
      | pred n ih =>
        have hback := hpi_imp ((π ^ (-(n : ℤ) - 1)) u)
        have heq : π ((π ^ (-(n : ℤ) - 1)) u) = (π ^ (-(n : ℤ))) u := by
          rw [← mul_apply, ← zpow_one_add, add_sub_cancel]
        rw [heq] at hback
        exact ih.trans hback.symm
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hsc_imp a b h
    · exact (hsc_imp a x h1).trans (hxy_same.trans (hsc_imp b y h2).symm)
    · exact (hsc_imp a y h1).trans (hxy_same.symm.trans (hsc_imp b x h2).symm)

private lemma cyc_mul_swap_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (hnot : ¬ π.SameCycle x y) :
    cyc (Equiv.swap x y * π) + 1 = cyc π := by
  classical
  let Q := Quotient (SameCycle.setoid π)
  let Q' := Quotient (SameCycle.setoid (Equiv.swap x y * π))
  let qx : Q := Quotient.mk _ x
  let qy : Q := Quotient.mk _ y
  have hqxy : qx ≠ qy := fun h => hnot (Quotient.exact h)
  let f : Q → Q' := Quotient.lift (fun a => Quotient.mk _ a) (fun a b h =>
    Quotient.sound ((sameCycle_mul_swap_of_not_sameCycle hnot a b).mpr (Or.inl h)))
  have hf_surj : Function.Surjective f := by
    intro q'
    induction q' using Quotient.inductionOn with
    | h a => exact ⟨Quotient.mk _ a, rfl⟩
  have hf_eq : ∀ q₁ q₂ : Q, f q₁ = f q₂ ↔ q₁ = q₂ ∨ (q₁ = qx ∧ q₂ = qy) ∨ (q₁ = qy ∧ q₂ = qx) := by
    intro q₁ q₂
    induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b =>
        constructor
        · intro h
          have hsc := (sameCycle_mul_swap_of_not_sameCycle hnot a b).mp (Quotient.exact h)
          rcases hsc with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Quotient.sound h1)
          · exact Or.inr (Or.inl ⟨Quotient.sound h1, Quotient.sound h2⟩)
          · exact Or.inr (Or.inr ⟨Quotient.sound h1, Quotient.sound h2⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h]
          · exact Quotient.sound ((sameCycle_mul_swap_of_not_sameCycle hnot a b).mpr
              (Or.inr (Or.inl ⟨Quotient.exact h1, Quotient.exact h2⟩)))
          · exact Quotient.sound ((sameCycle_mul_swap_of_not_sameCycle hnot a b).mpr
              (Or.inr (Or.inr ⟨Quotient.exact h1, Quotient.exact h2⟩)))
  have hbij : Nonempty ({q : Q // q ≠ qy} ≃ Q') := by
    refine ⟨Equiv.ofBijective (fun q => f q.1) ⟨?_, ?_⟩⟩
    · rintro ⟨q₁, h1⟩ ⟨q₂, h2⟩ heq
      apply Subtype.ext
      rcases (hf_eq q₁ q₂).mp heq with rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact (h2 rfl).elim
      · exact (h1 rfl).elim
    · intro q'
      obtain ⟨q, rfl⟩ := hf_surj q'
      by_cases hqy : q = qy
      · subst hqy
        exact ⟨⟨qx, hqxy⟩, (hf_eq qx qy).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨⟨q, hqy⟩, rfl⟩
  unfold cyc
  have hcard_eq : Nat.card Q' = Nat.card {q : Q // q ≠ qy} := (Nat.card_congr hbij.some).symm
  have : Fintype Q := Quotient.fintype (SameCycle.setoid π)
  have h1 : Nat.card Q = Fintype.card Q := Nat.card_eq_fintype_card
  have h2 : Nat.card {q : Q // q ≠ qy} = Fintype.card {q : Q // q ≠ qy} := Nat.card_eq_fintype_card
  have hsub : Fintype.card {q : Q // q ≠ qy} = (Finset.univ.erase qy).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun q => ⟨q.1, Finset.mem_erase.mpr ⟨q.2, Finset.mem_univ _⟩⟩,
      fun q => ⟨q.1, (Finset.mem_erase.mp q.2).1⟩, fun _ => rfl, fun _ => rfl⟩
  have herase : (Finset.univ.erase qy).card = Fintype.card Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ qy), Finset.card_univ]
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨qx⟩
  change Nat.card Q' + 1 = Nat.card Q
  omega

private lemma not_sameCycle_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (hxy : x ≠ y) (hsc : π.SameCycle x y) :
    ¬ (Equiv.swap x y * π).SameCycle x y := by
  classical
  let π' := Equiv.swap x y * π
  have hex : ∃ m : ℕ, 0 < m ∧ (π ^ m) x = y := by
    obtain ⟨k, hk⟩ := hsc
    have hpos : 0 < orderOf π := orderOf_pos π
    set r := (k % (orderOf π : ℤ)).toNat
    have hr_eq : (π ^ r) x = y := by
      have h1 : (π ^ (r : ℤ)) x = (π ^ k) x := by
        have hmod : (r : ℤ) = k % (orderOf π : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
        rw [hmod, zpow_mod_orderOf]
      simpa [zpow_natCast] using h1.trans hk
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr_eq
      simp at hr_eq
      exact hxy hr_eq
    exact ⟨r, hr_pos, hr_eq⟩
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : (π ^ m) x = y := (Nat.find_spec hex).2
  have hm_min : ∀ j, 0 < j → j < m → (π ^ j) x ≠ y := fun j hj1 hj2 h =>
    Nat.find_min hex hj2 ⟨hj1, h⟩
  have hwalk : ∀ j ≤ m - 1, (π' ^ j) x = (π ^ j) x := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      rw [pow_succ', mul_apply, hprev, pow_succ', mul_apply]
      have hne_y : π ((π ^ j) x) ≠ y := by
        rw [← mul_apply, ← pow_succ']
        exact hm_min (j + 1) (by omega) (by omega)
      have hne_x : π ((π ^ j) x) ≠ x := by
        intro hx
        rw [← mul_apply, ← pow_succ'] at hx
        have hlt : m - (j + 1) < m := by omega
        have hpos' : 0 < m - (j + 1) := by omega
        have heq' : (π ^ (m - (j + 1))) x = y := by
          have : (π ^ (m - (j + 1))) ((π ^ (j + 1)) x) = (π ^ m) x := by
            rw [← mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hx, hm_eq] at this
          exact this
        exact hm_min _ hpos' hlt heq'
      exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
  have hloop : (π' ^ m) x = x := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [pow_succ', mul_apply, hwalk (m - 1) le_rfl]
    have hpy : π ((π ^ (m - 1)) x) = y := by
      rw [← mul_apply, ← pow_succ', ← hm1]
      exact hm_eq
    simp [π', hpy]
  intro hsame
  obtain ⟨k, hk⟩ := hsame
  have hmod : (π' ^ (k % (m : ℤ))) x = (π' ^ k) x := by
    have hdiv := Int.emod_add_mul_ediv k m
    have hm_zpow : ∀ q : ℤ, (π' ^ ((m : ℤ) * q)) x = x := by
      intro q
      rw [zpow_mul, zpow_natCast]
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_apply, ih, hloop]
      | pred n ih =>
        have : (π' ^ m) (((π' ^ m) ^ (-(n : ℤ) - 1)) x) = x := by
          rw [← mul_apply, ← zpow_one_add, add_sub_cancel, ih]
        exact (π' ^ m).injective (this.trans hloop.symm)
    conv_rhs => rw [← hdiv, zpow_add, mul_apply, hm_zpow]
  set r := (k % (m : ℤ)).toNat
  have hr_lt : r < m := by
    have h1 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by positivity)
    have h2 : k % (m : ℤ) < m := Int.emod_lt_of_pos k (by positivity)
    omega
  have hr_eq : (π' ^ r) x = y := by
    have hr_z : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
    have h1 : (π' ^ (r : ℤ)) x = y := by rw [hr_z]; exact hmod.trans hk
    simpa [zpow_natCast] using h1
  rw [hwalk r (by omega)] at hr_eq
  by_cases hr0 : r = 0
  · rw [hr0] at hr_eq; simp at hr_eq; exact hxy hr_eq
  · exact hm_min r (by omega) hr_lt hr_eq

private lemma cyc_mul_swap_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (hxy : x ≠ y) (hsc : π.SameCycle x y) :
    cyc (Equiv.swap x y * π) = cyc π + 1 := by
  have hnot := not_sameCycle_mul_swap_of_sameCycle hxy hsc
  have h := cyc_mul_swap_of_not_sameCycle hnot
  rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h
  exact h.symm

private lemma cyc_mul_swap_ge {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x y : α) :
    cyc π ≤ cyc (Equiv.swap x y * π) + 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [Equiv.swap_self]
    change cyc π ≤ cyc (1 * π) + 1
    simp
  · by_cases hsc : π.SameCycle x y
    · rw [cyc_mul_swap_of_sameCycle hxy hsc]; omega
    · rw [cyc_mul_swap_of_not_sameCycle hsc]

private lemma cyc_mul_swap_le {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x y : α) :
    cyc (Equiv.swap x y * π) ≤ cyc π + 1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [Equiv.swap_self]
    change cyc (1 * π) ≤ cyc π + 1
    simp
  · by_cases hsc : π.SameCycle x y
    · rw [cyc_mul_swap_of_sameCycle hxy hsc]
    · have := cyc_mul_swap_of_not_sameCycle hsc; omega

private lemma cyc_mul_swap_right_le {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x y : α) :
    cyc (π * Equiv.swap x y) ≤ cyc π + 1 := by
  have hconj : cyc (π * Equiv.swap x y) = cyc (Equiv.swap x y * π) := by
    have : π * Equiv.swap x y = π.permCongr (Equiv.swap x y * π) := by
      ext a; simp
    rw [this]
    exact cyc_congr π _
  rw [hconj]
  exact cyc_mul_swap_le π x y

private lemma cyc_mul_swap_right_of_not_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {x y : α} (hnot : ¬ π.SameCycle x y) :
    cyc (π * Equiv.swap x y) + 1 = cyc π := by
  have hconj : cyc (π * Equiv.swap x y) = cyc (Equiv.swap x y * π) := by
    have : π * Equiv.swap x y = π.permCongr (Equiv.swap x y * π) := by
      ext a; simp
    rw [this]
    exact cyc_congr π _
  rw [hconj]
  exact cyc_mul_swap_of_not_sameCycle hnot

private lemma cyc_le_card {α : Type*} [Fintype α] (π : Equiv.Perm α) :
    cyc π ≤ Fintype.card α := by
  classical
  unfold cyc
  have : Fintype (Quotient (SameCycle.setoid π)) := Quotient.fintype _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective (Quotient.mk _) Quotient.exists_rep

private lemma sign_eq_neg_one_pow {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (Fintype.card α - cyc π) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    rw [map_one, Units.val_one, cyc_id, Nat.sub_self, pow_zero]
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one, ih]
    have hle1 : cyc f ≤ Fintype.card α := cyc_le_card f
    have hle2 : cyc (Equiv.swap x y * f) ≤ Fintype.card α := cyc_le_card _
    by_cases hsc : f.SameCycle x y
    · have h := cyc_mul_swap_of_sameCycle hxy hsc
      have heq : Fintype.card α - cyc f = (Fintype.card α - cyc (Equiv.swap x y * f)) + 1 := by omega
      rw [heq, pow_succ]
      ring
    · have h := cyc_mul_swap_of_not_sameCycle hsc
      have heq : Fintype.card α - cyc (Equiv.swap x y * f) = (Fintype.card α - cyc f) + 1 := by omega
      rw [heq, pow_succ]
      ring

end PermCycles

section EulerBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma card_dart_eq_two_mul_edgeFinset :
    Nat.card G.Dart = 2 * G.edgeFinset.card := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have h1 : Fintype.card G.Dart = ∑ v : V, Fintype.card {d : G.Dart // d.fst = v} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr ⟨fun d => ⟨d.fst, d, rfl⟩, fun p => p.2.1, fun _ => rfl,
      fun ⟨v, d, h⟩ => by subst h; rfl⟩
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe]
  refine Fintype.card_congr
    ⟨fun ⟨d, hd⟩ => ⟨d.snd, (G.mem_neighborFinset v d.snd).mpr (hd ▸ d.adj)⟩,
     fun w => ⟨⟨(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩, rfl⟩,
     fun ⟨⟨⟨a, b⟩, hab⟩, h⟩ => by dsimp at h; subst h; rfl,
     fun ⟨w, hw⟩ => rfl⟩

omit [DecidableRel G.Adj] in
private lemma cyc_isRotation_of_connected (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {r : Equiv.Perm G.Dart} (hr : isRotation G r) :
    cyc r = Nat.card V := by
  unfold cyc
  refine Nat.card_congr ?_
  refine Equiv.ofBijective (Quotient.lift (fun d : G.Dart => d.fst) (fun d e h => (hr d e).mp h)) ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h d₁ =>
      induction q₂ using Quotient.inductionOn with
      | h d₂ =>
        exact Quotient.sound ((hr d₁ d₂).mpr h)
  · intro v
    have hex : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
      omega
    obtain ⟨w, hw⟩ := hex
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ u _ hadj _ =>
      exact ⟨Quotient.mk _ ⟨(v, u), hadj⟩, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma dart_edge_eq_iff {d₁ d₂ : G.Dart} :
    d₁.edge = d₂.edge ↔ d₁ = d₂ ∨ d₁ = d₂.symm := by
  rcases d₁ with ⟨⟨u, v⟩, huv⟩
  rcases d₂ with ⟨⟨a, b⟩, hab⟩
  change s(u, v) = s(a, b) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · cases h; exact Or.inr ⟨rfl, rfl⟩

omit [DecidableEq V] in
private lemma euler_bound_and_parity (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {r : Equiv.Perm G.Dart} (hr : isRotation G r) :
    ∃ g : ℕ, 2 + Nat.card G.Dart / 2 = 2 * g + Nat.card V + faces G r := by
  classical
  have hmem : ∀ e ∈ G.edgeFinset, ∃ d : G.Dart, d.edge = e := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩
  let swapOf : Sym2 V → Equiv.Perm G.Dart := fun e =>
    if h : e ∈ G.edgeFinset then
      let d := Classical.choose (hmem e h)
      Equiv.swap d d.symm
    else 1
  have hcomm : ∀ e₁ e₂ : Sym2 V, Commute (swapOf e₁) (swapOf e₂) := by
    intro e₁ e₂
    by_cases he : e₁ = e₂
    · subst he; exact Commute.refl _
    · dsimp only [swapOf]
      split_ifs with h1 h2
      · apply Equiv.Perm.Disjoint.commute
        intro d
        by_cases hd : d.edge = e₁
        · right
          have hne1 : d ≠ Classical.choose (hmem e₂ h2) := by
            intro h; rw [h, Classical.choose_spec (hmem e₂ h2)] at hd; exact he hd.symm
          have hne2 : d ≠ (Classical.choose (hmem e₂ h2)).symm := by
            intro h; rw [h, SimpleGraph.Dart.edge_symm, Classical.choose_spec (hmem e₂ h2)] at hd
            exact he hd.symm
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · left
          have hne1 : d ≠ Classical.choose (hmem e₁ h1) := by
            intro h; rw [h, Classical.choose_spec (hmem e₁ h1)] at hd; exact hd rfl
          have hne2 : d ≠ (Classical.choose (hmem e₁ h1)).symm := by
            intro h; rw [h, SimpleGraph.Dart.edge_symm, Classical.choose_spec (hmem e₁ h1)] at hd
            exact hd rfl
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.one_right _
  let σ (S : Finset (Sym2 V)) : Equiv.Perm G.Dart :=
    S.noncommProd swapOf (fun a _ b _ _ => hcomm a b)
  have hσ_apply : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      ∀ d : G.Dart, (σ S) d = if d.edge ∈ S then d.symm else d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ d
      have h0 : σ ∅ = 1 := Finset.noncommProd_empty _ _
      rw [h0]; simp
    | @insert e S he ih =>
      intro hsub d
      have hsubS := Subset.trans (Finset.subset_insert _ _) hsub
      have heG := hsub (Finset.mem_insert_self e S)
      have hspec := Classical.choose_spec (hmem e heG)
      set d₀ := Classical.choose (hmem e heG)
      have h1 : σ (insert e S) = swapOf e * σ S :=
        Finset.noncommProd_insert_of_notMem _ _ _ _ he
      rw [h1, mul_apply, ih hsubS]
      by_cases hde : d.edge = e
      · rw [if_neg (hde ▸ he), if_pos (Finset.mem_insert.mpr (Or.inl hde))]
        simp only [swapOf, dif_pos heG]
        rcases (dart_edge_eq_iff G).mp (hde.trans hspec.symm) with rfl | rfl
        · exact Equiv.swap_apply_left _ _
        · rw [Equiv.swap_apply_right, SimpleGraph.Dart.symm_symm]
      · have hnot0 : d ≠ d₀ := fun h => hde (h ▸ hspec)
        have hnot0s : d ≠ d₀.symm := fun h => hde (by rw [h, SimpleGraph.Dart.edge_symm, hspec])
        have hnot0' : d.symm ≠ d₀ := fun h => hde (by rw [← SimpleGraph.Dart.edge_symm, h, hspec])
        have hnot0s' : d.symm ≠ d₀.symm := fun h => hnot0 (by rw [← d.symm_symm, h, d₀.symm_symm])
        by_cases hdS : d.edge ∈ S
        · rw [if_pos hdS, if_pos (Finset.mem_insert_of_mem hdS)]
          simp only [swapOf, dif_pos heG]
          exact Equiv.swap_apply_of_ne_of_ne hnot0' hnot0s'
        · rw [if_neg hdS, if_neg (by simp [hde, hdS])]
          simp only [swapOf, dif_pos heG]
          exact Equiv.swap_apply_of_ne_of_ne hnot0 hnot0s
  have hsign_σ : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      (Equiv.Perm.sign (σ S) : ℤ) = (-1 : ℤ) ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : σ ∅ = 1 := Finset.noncommProd_empty _ _
      rw [h0]; simp
    | @insert e S he ih =>
      intro hsub
      have heG := hsub (Finset.mem_insert_self e S)
      have h1 : σ (insert e S) = swapOf e * σ S :=
        Finset.noncommProd_insert_of_notMem _ _ _ _ he
      rw [h1, map_mul, Units.val_mul, ih (Subset.trans (Finset.subset_insert _ _) hsub),
        Finset.card_insert_of_notMem he, pow_succ']
      congr 1
      simp only [swapOf, dif_pos heG]
      rw [Equiv.Perm.sign_swap (Classical.choose (hmem e heG)).symm_ne.symm]
      rfl
  let G_S (S : Finset (Sym2 V)) : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ s(u, v) ∈ S
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  let comp (S : Finset (Sym2 V)) : ℕ := Nat.card (G_S S).ConnectedComponent
  have hinv : ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset →
      cyc (r * σ S) + Nat.card V ≤ 2 * comp S + S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hσ0 : σ ∅ = 1 := Finset.noncommProd_empty _ _
      rw [hσ0, mul_one, cyc_isRotation_of_connected G hconn hcard hr, Finset.card_empty, add_zero]
      have hcomp0 : comp ∅ = Nat.card V := by
        unfold comp
        refine (Nat.card_congr ?_).symm
        refine Equiv.ofBijective (fun v : V => (G_S ∅).connectedComponentMk v) ⟨?_, ?_⟩
        · intro u v h
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
          cases p with
          | nil => rfl
          | cons hadj _ => exact (Finset.notMem_empty _ hadj.2).elim
        · intro c
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h v => exact ⟨v, rfl⟩
      omega
    | @insert e S he ih =>
      intro hsub
      have hsubS : S ⊆ G.edgeFinset := Subset.trans (Finset.subset_insert _ _) hsub
      have hIH := ih hsubS
      have heG : e ∈ G.edgeFinset := hsub (Finset.mem_insert_self e S)
      set d₀ := Classical.choose (hmem e heG)
      have hd₀_edge : d₀.edge = e := Classical.choose_spec (hmem e heG)
      have hσ_ins : σ (insert e S) = σ S * Equiv.swap d₀ d₀.symm := by
        have h1 : σ (insert e S) = swapOf e * σ S :=
          Finset.noncommProd_insert_of_notMem _ _ _ _ he
        rw [h1]
        have hcm : Commute (swapOf e) (σ S) :=
          Finset.noncommProd_commute _ _ _ _ (fun b _ => hcomm e b)
        rw [hcm.eq]
        simp only [swapOf, dif_pos heG, d₀]
      rw [hσ_ins, ← mul_assoc, Finset.card_insert_of_notMem he]
      have hreach_sub : ∀ d₁ d₂ : G.Dart, (r * σ S).SameCycle d₁ d₂ →
          (G_S S).Reachable d₁.fst d₂.fst := by
        have hstep : ∀ d : G.Dart, (G_S S).Reachable d.fst ((r * σ S) d).fst := by
          intro d
          have h1 : (r ((σ S) d)).fst = ((σ S) d).fst := ((hr _ _).mp ⟨1, rfl⟩).symm
          change (G_S S).Reachable d.fst (r ((σ S) d)).fst
          rw [h1, hσ_apply S hsubS d]
          split_ifs with hdS
          · exact SimpleGraph.Adj.reachable ⟨d.adj, hdS⟩
          · exact SimpleGraph.Reachable.refl _
        intro d₁ d₂ hsc
        obtain ⟨k, rfl⟩ := hsc
        induction k using Int.induction_on with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ n ih =>
          rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_apply]
          exact ih.trans (hstep _)
        | pred n ih =>
          have hb := hstep (((r * σ S) ^ (-(n : ℤ) - 1)) d₁)
          have heq : (r * σ S) (((r * σ S) ^ (-(n : ℤ) - 1)) d₁) = ((r * σ S) ^ (-(n : ℤ))) d₁ := by
            rw [← mul_apply, ← zpow_one_add, add_sub_cancel]
          rw [heq] at hb
          exact ih.trans hb.symm
      by_cases hsame : (G_S S).Reachable d₀.fst d₀.snd
      · have hcomp_eq : comp (insert e S) = comp S := by
          unfold comp
          refine Nat.card_congr ?_
          have hiff : ∀ u v : V, (G_S (insert e S)).Reachable u v ↔ (G_S S).Reachable u v := by
            intro u v
            constructor
            · intro ⟨p⟩
              induction p with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons a b c hadj _ ih =>
                rcases Finset.mem_insert.mp hadj.2 with heq | hmemS
                · have hsym : s(a, b) = s(d₀.fst, d₀.snd) := heq.trans hd₀_edge.symm
                  rw [Sym2.eq_iff] at hsym
                  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hsame.trans ih
                  · exact hsame.symm.trans ih
                · have hadjS : (G_S S).Adj a b := ⟨hadj.1, hmemS⟩
                  exact hadjS.reachable.trans ih
            · exact fun h => h.mono (show G_S S ≤ G_S (insert e S) from
                fun _ _ h' => ⟨h'.1, Finset.mem_insert_of_mem h'.2⟩)
          refine Equiv.ofBijective (Quot.lift (fun v => (G_S S).connectedComponentMk v)
            (fun u v h => SimpleGraph.ConnectedComponent.sound ((hiff u v).mp h))) ⟨?_, ?_⟩
          · intro c₁ c₂ h
            induction c₁ using SimpleGraph.ConnectedComponent.ind with
            | h u =>
              induction c₂ using SimpleGraph.ConnectedComponent.ind with
              | h v =>
                exact SimpleGraph.ConnectedComponent.sound ((hiff u v).mpr (SimpleGraph.ConnectedComponent.exact h))
          · intro c
            induction c using SimpleGraph.ConnectedComponent.ind with
            | h u => exact ⟨(G_S (insert e S)).connectedComponentMk u, rfl⟩
        have hle := cyc_mul_swap_right_le (r * σ S) d₀ d₀.symm
        omega
      · have hnot_sc : ¬ (r * σ S).SameCycle d₀ d₀.symm := fun h => hsame (hreach_sub d₀ d₀.symm h)
        have hcyc_drop : cyc (r * σ S * Equiv.swap d₀ d₀.symm) + 1 = cyc (r * σ S) :=
          cyc_mul_swap_right_of_not_sameCycle hnot_sc
        let C1 := (G_S S).ConnectedComponent
        let C2 := (G_S (insert e S)).ConnectedComponent
        let ca : C1 := (G_S S).connectedComponentMk d₀.fst
        let cb : C1 := (G_S S).connectedComponentMk d₀.snd
        have hcab : ca ≠ cb := fun h => hsame (SimpleGraph.ConnectedComponent.exact h)
        have hiff : ∀ u v : V, (G_S (insert e S)).Reachable u v ↔
            (G_S S).Reachable u v ∨
              ((G_S S).Reachable u d₀.fst ∧ (G_S S).Reachable v d₀.snd) ∨
              ((G_S S).Reachable u d₀.snd ∧ (G_S S).Reachable v d₀.fst) := by
          intro u v
          constructor
          · intro ⟨p⟩
            induction p with
            | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
            | @cons a b c hadj _ ih =>
              rcases Finset.mem_insert.mp hadj.2 with heq | hmemS
              · have hsym : s(a, b) = s(d₀.fst, d₀.snd) := heq.trans hd₀_edge.symm
                rw [Sym2.eq_iff] at hsym
                rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h.symm⟩)
                  · exact (hsame h1.symm).elim
                  · exact Or.inl h2.symm
                · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h.symm⟩)
                  · exact Or.inl h2.symm
                  · exact (hsame h1).elim
              · have hab : (G_S S).Reachable a b := SimpleGraph.Adj.reachable ⟨hadj.1, hmemS⟩
                rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (hab.trans h)
                · exact Or.inr (Or.inl ⟨hab.trans h1, h2⟩)
                · exact Or.inr (Or.inr ⟨hab.trans h1, h2⟩)
          · have hedge : (G_S (insert e S)).Reachable d₀.fst d₀.snd :=
              SimpleGraph.Adj.reachable ⟨d₀.adj, by
                show d₀.edge ∈ insert e S; rw [hd₀_edge]; exact Finset.mem_insert_self _ _⟩
            have hmono : ∀ a b, (G_S S).Reachable a b → (G_S (insert e S)).Reachable a b :=
              fun _ _ h => h.mono (show G_S S ≤ G_S (insert e S) from
                fun _ _ h' => ⟨h'.1, Finset.mem_insert_of_mem h'.2⟩)
            rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hmono _ _ h
            · exact (hmono _ _ h1).trans (hedge.trans (hmono _ _ h2).symm)
            · exact (hmono _ _ h1).trans (hedge.symm.trans (hmono _ _ h2).symm)
        let f : C1 → C2 := Quot.lift (fun v => (G_S (insert e S)).connectedComponentMk v)
          (fun u v h => SimpleGraph.ConnectedComponent.sound ((hiff u v).mpr (Or.inl h)))
        have hbij : Nonempty ({c : C1 // c ≠ cb} ≃ C2) := by
          refine ⟨Equiv.ofBijective (fun c => f c.1) ⟨?_, ?_⟩⟩
          · rintro ⟨c₁, h1⟩ ⟨c₂, h2⟩ heq
            apply Subtype.ext
            induction c₁ using SimpleGraph.ConnectedComponent.ind with
            | h u =>
              induction c₂ using SimpleGraph.ConnectedComponent.ind with
              | h v =>
                rcases (hiff u v).mp (SimpleGraph.ConnectedComponent.exact heq) with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · exact SimpleGraph.ConnectedComponent.sound h
                · exact (h2 (SimpleGraph.ConnectedComponent.sound h2')).elim
                · exact (h1 (SimpleGraph.ConnectedComponent.sound h1')).elim
          · intro c₂
            induction c₂ using SimpleGraph.ConnectedComponent.ind with
            | h u =>
              by_cases hu : (G_S S).connectedComponentMk u = cb
              · refine ⟨⟨ca, hcab⟩, SimpleGraph.ConnectedComponent.sound ((hiff d₀.fst u).mpr
                  (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.ConnectedComponent.exact hu⟩)))⟩
              · exact ⟨⟨(G_S S).connectedComponentMk u, hu⟩, rfl⟩
        have hcomp_drop : comp (insert e S) + 1 = comp S := by
          unfold comp
          have hcard_eq : Nat.card C2 = Nat.card {c : C1 // c ≠ cb} := (Nat.card_congr hbij.some).symm
          have : Fintype C1 := Fintype.ofSurjective (G_S S).connectedComponentMk (fun c => by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | h v => exact ⟨v, rfl⟩)
          have h1 : Nat.card C1 = Fintype.card C1 := Nat.card_eq_fintype_card
          have h2 : Nat.card {c : C1 // c ≠ cb} = Fintype.card {c : C1 // c ≠ cb} := Nat.card_eq_fintype_card
          have hsub' : Fintype.card {c : C1 // c ≠ cb} = (Finset.univ.erase cb).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr ⟨fun c => ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩⟩,
              fun c => ⟨c.1, (Finset.mem_erase.mp c.2).1⟩, fun _ => rfl, fun _ => rfl⟩
          have herase : (Finset.univ.erase cb).card = Fintype.card C1 - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ cb), Finset.card_univ]
          have hpos : 0 < Fintype.card C1 := Fintype.card_pos_iff.mpr ⟨ca⟩
          change Nat.card C2 + 1 = Nat.card C1
          omega
        omega
  have hfull := hinv G.edgeFinset Subset.rfl
  have hσ_full : σ G.edgeFinset = reverseDart G := by
    refine Equiv.ext fun d => ?_
    rw [hσ_apply G.edgeFinset Subset.rfl d, if_pos (G.mem_edgeFinset.mpr d.edge_mem)]
    rfl
  have hcomp_full : comp G.edgeFinset = 1 := by
    unfold comp
    have : Nonempty V := hconn.nonempty
    have hconn' : (G_S G.edgeFinset).Connected :=
      SimpleGraph.Connected.mk (fun u v => (hconn u v).mono (fun a b h => ⟨h, G.mem_edgeFinset.mpr h⟩))
    have hsub : Subsingleton (G_S G.edgeFinset).ConnectedComponent := ⟨fun c₁ c₂ => by
      induction c₁ using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with
        | h v => exact SimpleGraph.ConnectedComponent.sound (hconn' u v)⟩
    have hne : Nonempty (G_S G.edgeFinset).ConnectedComponent :=
      ⟨(G_S G.edgeFinset).connectedComponentMk hconn.nonempty.some⟩
    have : Unique (G_S G.edgeFinset).ConnectedComponent := uniqueOfSubsingleton hne.some
    exact Nat.card_unique
  rw [hσ_full, hcomp_full] at hfull
  have hE : Nat.card G.Dart / 2 = G.edgeFinset.card := by
    rw [card_dart_eq_two_mul_edgeFinset G, Nat.mul_div_cancel_left _ (by decide)]
  have hle : Nat.card V + faces G r ≤ 2 + Nat.card G.Dart / 2 := by
    change Nat.card V + cyc (r * reverseDart G) ≤ 2 + Nat.card G.Dart / 2
    omega
  have hsign : (Equiv.Perm.sign (r * reverseDart G) : ℤ) =
      (Equiv.Perm.sign r : ℤ) * (Equiv.Perm.sign (reverseDart G) : ℤ) := by
    rw [map_mul, Units.val_mul]
  rw [sign_eq_neg_one_pow, sign_eq_neg_one_pow, ← hσ_full, hsign_σ G.edgeFinset Subset.rfl,
    ← pow_add, hσ_full] at hsign
  have hcr : cyc r = Nat.card V := cyc_isRotation_of_connected G hconn hcard hr
  have hD_le1 : cyc r ≤ Fintype.card G.Dart := cyc_le_card r
  have hD_le2 : cyc (r * reverseDart G) ≤ Fintype.card G.Dart := cyc_le_card _
  have hpar : (Fintype.card G.Dart - cyc (r * reverseDart G)) % 2 =
      (Fintype.card G.Dart - cyc r + G.edgeFinset.card) % 2 := by
    rw [neg_one_pow_eq_pow_mod_two (Fintype.card G.Dart - cyc (r * reverseDart G)),
      neg_one_pow_eq_pow_mod_two (Fintype.card G.Dart - cyc r + G.edgeFinset.card)] at hsign
    by_contra hne
    have h1 := Nat.mod_two_eq_zero_or_one (Fintype.card G.Dart - cyc (r * reverseDart G))
    have h2 := Nat.mod_two_eq_zero_or_one (Fintype.card G.Dart - cyc r + G.edgeFinset.card)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hsign hne <;> omega
  have hfaces_eq : faces G r = cyc (r * reverseDart G) := rfl
  refine ⟨(2 + Nat.card G.Dart / 2 - (Nat.card V + faces G r)) / 2, ?_⟩
  omega

end EulerBound

section GraphIso

private lemma orientableGenus_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    orientableGenus G = orientableGenus H := by
  let eD : G.Dart ≃ H.Dart :=
    { toFun := fun d => ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
      invFun := fun d => ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
      left_inv := fun d => by cases d; simp
      right_inv := fun d => by cases d; simp }
  have hD : Nat.card G.Dart = Nat.card H.Dart := Nat.card_congr eD
  have hV : Nat.card V = Nat.card W := Nat.card_congr e.toEquiv
  have hrev : eD.permCongr (reverseDart G) = reverseDart H := by
    refine Equiv.ext fun d => ?_
    cases d; apply SimpleGraph.Dart.ext; simp [eD, reverseDart, Equiv.permCongr_apply]; rfl
  unfold orientableGenus
  rw [hD]
  split_ifs with h0
  · rfl
  · congr 1
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, heq⟩
      refine ⟨eD.permCongr r, ?_, ?_⟩
      · intro d₁ d₂
        have h1 : (eD.permCongr r).SameCycle d₁ d₂ ↔ r.SameCycle (eD.symm d₁) (eD.symm d₂) := by
          constructor
          · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
            rw [← permCongr_zpow eD r k] at hk
            exact eD.injective (by simpa using hk)
          · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
            rw [← permCongr_zpow eD r k]
            show eD ((r ^ k) (eD.symm d₁)) = d₂; rw [hk, eD.apply_symm_apply]
        rw [h1, hr]
        show e.symm d₁.fst = e.symm d₂.fst ↔ d₁.fst = d₂.fst
        exact e.symm.injective.eq_iff
      · have hf : faces H (eD.permCongr r) = faces G r := by
          unfold faces
          rw [← hrev, ← permCongr_mul]
          exact cyc_congr eD (r * reverseDart G)
        rw [← hV, hf]
        exact heq
    · rintro ⟨r, hr, heq⟩
      refine ⟨eD.symm.permCongr r, ?_, ?_⟩
      · intro d₁ d₂
        have h1 : (eD.symm.permCongr r).SameCycle d₁ d₂ ↔ r.SameCycle (eD d₁) (eD d₂) := by
          constructor
          · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
            rw [← permCongr_zpow eD.symm r k] at hk
            exact eD.symm.injective (by simpa using hk)
          · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
            rw [← permCongr_zpow eD.symm r k]
            show eD.symm ((r ^ k) (eD d₁)) = d₂; rw [hk, eD.symm_apply_apply]
        rw [h1, hr]
        show e d₁.fst = e d₂.fst ↔ d₁.fst = d₂.fst
        exact e.injective.eq_iff
      · have hrev' : eD.symm.permCongr (reverseDart H) = reverseDart G := by
          refine Equiv.ext fun d => ?_
          cases d; apply SimpleGraph.Dart.ext; simp [eD, reverseDart, Equiv.permCongr_apply]; rfl
        have hf : faces G (eD.symm.permCongr r) = faces H r := by
          unfold faces
          rw [← hrev', ← permCongr_mul]
          exact cyc_congr eD.symm (r * reverseDart H)
        rw [hV, hf]
        exact heq

private def johnsonComplIso (n k : ℕ) (hk : k ≤ n) :
    johnson n k ≃g johnson n (n - k) where
  toFun S := ⟨Finset.univ \ S.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, S.2]⟩
  invFun S := ⟨Finset.univ \ S.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, S.2]
    omega⟩
  left_inv S := by ext x; simp
  right_inv S := by ext x; simp
  map_rel_iff' := by
    intro S T
    simp only [johnson, Equiv.coe_fn_mk]
    have hne : (⟨Finset.univ \ S.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, S.2]⟩ :
          Vertex n (n - k)) ≠
        ⟨Finset.univ \ T.1, by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, T.2]⟩ ↔
        S ≠ T := by
      constructor
      · intro h heq; subst heq; exact h rfl
      · intro h heq; apply h; ext x
        have hx := Finset.ext_iff.mp (congrArg Subtype.val heq) x
        simp at hx; exact not_iff_not.mp hx
    have hinter : (Finset.univ \ S.1) ∩ (Finset.univ \ T.1) = Finset.univ \ (S.1 ∪ T.1) := by
      ext x; simp [not_or]
    have hcard_inter : ((Finset.univ \ S.1) ∩ (Finset.univ \ T.1)).card =
        n - (2 * k - (S.1 ∩ T.1).card) := by
      rw [hinter, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hu := Finset.card_union_add_card_inter S.1 T.1
      rw [S.2, T.2] at hu
      omega
    have hle_inter : (S.1 ∩ T.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq S.2
    have hle_union : 2 * k - (S.1 ∩ T.1).card ≤ n := by
      have hu := Finset.card_union_add_card_inter S.1 T.1
      have hle : (S.1 ∪ T.1).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (S.1 ∪ T.1)
      rw [S.2, T.2] at hu
      omega
    rw [hne, hcard_inter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

end GraphIso

section Splicing

private lemma splice_cycles {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (f : α → ℕ) (m : ℕ)
    (hpres : ∀ a b, π.SameCycle a b → f a = f b)
    (hcount : cyc π = m + (Finset.univ.image f).card) :
    ∃ (L : List (α × α)), L.length = m ∧
      let π' := L.foldr (fun p q => Equiv.swap p.1 p.2 * q) π
      (∀ a b, π'.SameCycle a b ↔ f a = f b) := by
  classical
  induction m generalizing π with
  | zero =>
    refine ⟨[], rfl, fun a b => ⟨hpres a b, ?_⟩⟩
    let Q := Quotient (SameCycle.setoid π)
    let g : Q → Finset.univ.image f := Quotient.lift
      (fun a => ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
      (fun u v h => Subtype.ext (hpres u v h))
    have hg_surj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨Quotient.mk _ u, rfl⟩
    have : Fintype Q := Quotient.fintype _
    have hcard_eq : Fintype.card Q = Fintype.card (Finset.univ.image f) := by
      rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
      simpa [cyc] using hcount
    have hg_inj : Function.Injective g :=
      ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard_eq⟩).1
    intro hfab
    exact Quotient.exact (hg_inj (Subtype.ext hfab))
  | succ m ih =>
    have hex : ∃ a b : α, f a = f b ∧ ¬ π.SameCycle a b := by
      by_contra hall
      push Not at hall
      let Q := Quotient (SameCycle.setoid π)
      let g : Q → Finset.univ.image f := Quotient.lift
        (fun a => ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
        (fun u v h => Subtype.ext (hpres u v h))
      have hg_inj : Function.Injective g := by
        intro q₁ q₂ h
        induction q₁ using Quotient.inductionOn with
        | h u =>
          induction q₂ using Quotient.inductionOn with
          | h v =>
            exact Quotient.sound (hall u v (congrArg Subtype.val h))
      have : Fintype Q := Quotient.fintype _
      have hle := Fintype.card_le_of_injective g hg_inj
      rw [Fintype.card_coe] at hle
      have hQ : Fintype.card Q = cyc π := (Nat.card_eq_fintype_card).symm
      omega
    obtain ⟨a, b, hfab, hnot⟩ := hex
    let π₁ := Equiv.swap a b * π
    have hpres₁ : ∀ u v, π₁.SameCycle u v → f u = f v := by
      intro u v h
      rcases (sameCycle_mul_swap_of_not_sameCycle hnot u v).mp h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpres u v h1
      · exact (hpres u a h1).trans (hfab.trans (hpres v b h2).symm)
      · exact (hpres u b h1).trans (hfab.symm.trans (hpres v a h2).symm)
    have hcount₁ : cyc π₁ = m + (Finset.univ.image f).card := by
      have h := cyc_mul_swap_of_not_sameCycle hnot
      dsimp only [π₁]
      omega
    obtain ⟨L, hlen, hfinal⟩ := ih π₁ hpres₁ hcount₁
    refine ⟨L ++ [(a, b)], by simp [hlen], ?_⟩
    simpa [List.foldr_append] using hfinal

private lemma cyc_foldr_swap_ge {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (α × α)) (π : Equiv.Perm α) :
    cyc π ≤ cyc (L.foldr (fun p q => Equiv.swap p.1 p.2 * q) π) + L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h := cyc_mul_swap_ge (L.foldr (fun p q => Equiv.swap p.1 p.2 * q) π) p.1 p.2
    omega

private lemma foldr_swap_mul {α : Type*} [DecidableEq α]
    (L : List (α × α)) (π σ : Equiv.Perm α) :
    L.foldr (fun p q => Equiv.swap p.1 p.2 * q) π * σ =
      L.foldr (fun p q => Equiv.swap p.1 p.2 * q) (π * σ) := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [List.foldr_cons, mul_assoc, ih]

end Splicing

section JohnsonGluing

private lemma johnson_connected (n t : ℕ) (ht : t ≤ n) : (johnson n t).Connected := by
  have : Nonempty (Vertex n t) := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Fintype.card_fin] using ht)
    exact ⟨⟨S, hS⟩⟩
  refine SimpleGraph.Connected.mk (fun S T => ?_)
  suffices ∀ d : ℕ, ∀ A B : Vertex n t, (A.1 \ B.1).card = d → (johnson n t).Reachable A B from
    this (S.1 \ T.1).card S T rfl
  intro d
  induction d with
  | zero =>
    intro A B hd
    have hsub : A.1 ⊆ B.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd)
    have heq : A = B := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
    subst heq; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro A B hd
    have hne1 : (A.1 \ B.1).Nonempty := Finset.card_pos.mp (by omega)
    have hne2 : (B.1 \ A.1).Nonempty := by
      apply Finset.card_pos.mp
      have h1 := Finset.card_sdiff_add_card_inter A.1 B.1
      have h2 := Finset.card_sdiff_add_card_inter B.1 A.1
      rw [A.2] at h1
      rw [B.2, Finset.inter_comm B.1 A.1] at h2
      omega
    obtain ⟨x, hx⟩ := hne1
    obtain ⟨y, hy⟩ := hne2
    have hxA : x ∈ A.1 := (Finset.mem_sdiff.mp hx).1
    have hxB : x ∉ B.1 := (Finset.mem_sdiff.mp hx).2
    have hyB : y ∈ B.1 := (Finset.mem_sdiff.mp hy).1
    have hyA : y ∉ A.1 := (Finset.mem_sdiff.mp hy).2
    let C : Vertex n t := ⟨insert y (A.1.erase x), by
      rw [Finset.card_insert_of_notMem (fun h => hyA (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hxA, A.2]
      have : 0 < A.1.card := Finset.card_pos.mpr ⟨x, hxA⟩
      omega⟩
    have hadj : (johnson n t).Adj A C := by
      refine ⟨fun h => hyA (by rw [h]; exact Finset.mem_insert_self _ _), ?_⟩
      have hinter : A.1 ∩ C.1 = A.1.erase x := by
        ext z
        simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hzA, rfl | ⟨hzx, _⟩⟩
          · exact (hyA hzA).elim
          · exact ⟨hzx, hzA⟩
        · rintro ⟨hzx, hzA⟩
          exact ⟨hzA, Or.inr ⟨hzx, hzA⟩⟩
      rw [hinter, Finset.card_erase_of_mem hxA, A.2]
      have : 0 < A.1.card := Finset.card_pos.mpr ⟨x, hxA⟩
      omega
    have hdiff : (C.1 \ B.1).card = d := by
      have heq : C.1 \ B.1 = (A.1 \ B.1).erase x := by
        ext z
        simp only [C, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hzA⟩, hzB⟩
          · exact (hzB hyB).elim
          · exact ⟨hzx, hzA, hzB⟩
        · rintro ⟨hzx, hzA, hzB⟩
          exact ⟨Or.inr ⟨hzx, hzA⟩, hzB⟩
      rw [heq, Finset.card_erase_of_mem hx, hd]
      omega
    exact hadj.reachable.trans (ih C B hdiff)

private lemma card_vertex (n t : ℕ) : Nat.card (Vertex n t) = n.choose t := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {S : Finset (Fin n) // S.card = t} = n.choose t
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = t)) =
      (Finset.univ : Finset (Fin n)).powersetCard t := by
    ext S; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma cyc_prod_right {B D : Type*} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    (π : Equiv.Perm D) :
    cyc (Equiv.prodCongr (Equiv.refl B) π) = Fintype.card B * cyc π := by
  classical
  let σ : Equiv.Perm (B × D) := Equiv.prodCongr (Equiv.refl B) π
  have hpow : ∀ (m : ℤ) (p : B × D), (σ ^ m) p = (p.1, (π ^ m) p.2) := by
    intro m p
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, mul_apply, ih, zpow_add, zpow_one, mul_apply]
      rfl
    | pred m ih =>
      have h1 : σ ((σ ^ (-(m : ℤ) - 1)) p) = (p.1, (π ^ (-(m : ℤ))) p.2) := by
        rw [← mul_apply, ← zpow_one_add, add_sub_cancel, ih]
      apply σ.injective
      rw [h1]
      change (p.1, (π ^ (-(m : ℤ))) p.2) = (p.1, π ((π ^ (-(m : ℤ) - 1)) p.2))
      rw [← mul_apply, ← zpow_one_add, add_sub_cancel]
  have hsc : ∀ p q : B × D, σ.SameCycle p q ↔ p.1 = q.1 ∧ π.SameCycle p.2 q.2 := by
    intro p q
    constructor
    · rintro ⟨k, hk⟩
      rw [hpow] at hk
      have hf := congrArg Prod.fst hk
      have hs := congrArg Prod.snd hk
      dsimp at hf hs
      exact ⟨hf, ⟨k, hs⟩⟩
    · rintro ⟨h1, ⟨k, hk⟩⟩
      exact ⟨k, by rw [hpow]; exact Prod.ext h1 hk⟩
  unfold cyc
  have hbij : Nonempty (Quotient (SameCycle.setoid σ) ≃ B × Quotient (SameCycle.setoid π)) := by
    refine ⟨Equiv.ofBijective (Quotient.lift (fun p => (p.1, Quotient.mk _ p.2))
      (fun p q h => Prod.ext ((hsc p q).mp h).1 (Quotient.sound ((hsc p q).mp h).2))) ⟨?_, ?_⟩⟩
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with
      | h p₁ =>
        induction q₂ using Quotient.inductionOn with
        | h p₂ =>
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp at h1 h2
          exact Quotient.sound ((hsc p₁ p₂).mpr ⟨h1, Quotient.exact h2⟩)
    · rintro ⟨b, q⟩
      induction q using Quotient.inductionOn with
      | h d => exact ⟨Quotient.mk _ (b, d), rfl⟩
  rw [Nat.card_congr hbij.some, Nat.card_prod, Nat.card_eq_fintype_card]

private noncomputable def complEquivFin (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (C : Vertex n (t - 1)) : {x : Fin n // x ∉ C.1} ≃ Fin (n - t + 1) :=
  (Equiv.subtypeEquivRight (fun x => by simp)).trans
    ((Finset.univ \ C.1).equivFinOfCardEq (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, C.2]
      omega))

private noncomputable def uniqueDiff {n : ℕ} (A B : Finset (Fin n)) (h : (A \ B).card = 1) : Fin n :=
  (Finset.card_eq_one.mp h).choose

private lemma uniqueDiff_eq {n : ℕ} (A B : Finset (Fin n)) (h : (A \ B).card = 1) :
    A \ B = {uniqueDiff A B h} :=
  (Finset.card_eq_one.mp h).choose_spec

private lemma uniqueDiff_mem {n : ℕ} (A B : Finset (Fin n)) (h : (A \ B).card = 1) :
    uniqueDiff A B h ∈ A \ B := by
  rw [uniqueDiff_eq]; exact Finset.mem_singleton_self _

private lemma uniqueDiff_eq_of_sdiff {n : ℕ} (A B : Finset (Fin n)) (h : (A \ B).card = 1)
    {x : Fin n} (hs : A \ B = {x}) : uniqueDiff A B h = x :=
  Finset.singleton_injective ((uniqueDiff_eq A B h).symm.trans hs)

private lemma johnson_dart_sdiff_card {n t : ℕ} (d : (johnson n t).Dart) :
    (d.fst.1 \ d.snd.1).card = 1 := by
  have h1 := Finset.card_sdiff_add_card_inter d.fst.1 d.snd.1
  rw [d.fst.2] at h1; have := d.adj.2; omega

private lemma johnson_dart_sdiff_card_symm {n t : ℕ} (d : (johnson n t).Dart) :
    (d.snd.1 \ d.fst.1).card = 1 := by
  have h1 := Finset.card_sdiff_add_card_inter d.snd.1 d.fst.1
  rw [d.snd.2, Finset.inter_comm] at h1; have := d.adj.2; omega

private noncomputable def johnsonDartTo (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (d : (johnson n t).Dart) : Vertex n (t - 1) × (⊤ : SimpleGraph (Fin (n - t + 1))).Dart :=
  let eC := complEquivFin n t ht h2t
  let C : Vertex n (t - 1) := ⟨d.fst.1 ∩ d.snd.1, by have := d.adj.2; omega⟩
  let x := uniqueDiff d.fst.1 d.snd.1 (johnson_dart_sdiff_card d)
  let y := uniqueDiff d.snd.1 d.fst.1 (johnson_dart_sdiff_card_symm d)
  have hx_mem : x ∈ d.fst.1 \ d.snd.1 := uniqueDiff_mem _ _ _
  have hy_mem : y ∈ d.snd.1 \ d.fst.1 := uniqueDiff_mem _ _ _
  have hx_notC : x ∉ C.1 := fun h => (Finset.mem_sdiff.mp hx_mem).2 (Finset.mem_inter.mp h).2
  have hy_notC : y ∉ C.1 := fun h => (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_inter.mp h).1
  have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hx_mem).2 (h ▸ (Finset.mem_sdiff.mp hy_mem).1)
  (C, ⟨(eC C ⟨x, hx_notC⟩, eC C ⟨y, hy_notC⟩), fun h => hxy (congrArg Subtype.val ((eC C).injective h))⟩)

private noncomputable def johnsonDartFrom (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (p : Vertex n (t - 1) × (⊤ : SimpleGraph (Fin (n - t + 1))).Dart) : (johnson n t).Dart :=
  let eC := complEquivFin n t ht h2t
  let C := p.1
  let d := p.2
  let x := ((eC C).symm d.fst).1
  let y := ((eC C).symm d.snd).1
  have hx : x ∉ C.1 := ((eC C).symm d.fst).2
  have hy : y ∉ C.1 := ((eC C).symm d.snd).2
  have hxy : x ≠ y := fun h => d.adj ((eC C).symm.injective (Subtype.ext h))
  let S : Vertex n t := ⟨insert x C.1, by rw [Finset.card_insert_of_notMem hx, C.2]; omega⟩
  let T : Vertex n t := ⟨insert y C.1, by rw [Finset.card_insert_of_notMem hy, C.2]; omega⟩
  have hST : S ≠ T := fun h => hx (by
    have hxS : x ∈ S.1 := Finset.mem_insert_self _ _
    have hxT : x ∈ T.1 := h ▸ hxS
    rcases Finset.mem_insert.mp hxT with h1 | h2
    · exact (hxy h1).elim
    · exact h2)
  have hinter : S.1 ∩ T.1 = C.1 := by
    ext z
    simp only [S, T, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, h2 | hz2⟩
      · exact (hxy h2).elim
      · exact (hx hz2).elim
      · exact hz
      · exact hz
    · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
  ⟨(S, T), ⟨hST, by rw [hinter, C.2]; omega⟩⟩

private lemma johnsonDartFrom_fst (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (C : Vertex n (t - 1)) (d : (⊤ : SimpleGraph (Fin (n - t + 1))).Dart) :
    (johnsonDartFrom n t ht h2t (C, d)).fst.1 =
      insert ((complEquivFin n t ht h2t C).symm d.fst).1 C.1 := rfl

private lemma johnsonDartFrom_snd (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (C : Vertex n (t - 1)) (d : (⊤ : SimpleGraph (Fin (n - t + 1))).Dart) :
    (johnsonDartFrom n t ht h2t (C, d)).snd.1 =
      insert ((complEquivFin n t ht h2t C).symm d.snd).1 C.1 := rfl

private lemma johnsonDartFrom_symm (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (C : Vertex n (t - 1)) (d : (⊤ : SimpleGraph (Fin (n - t + 1))).Dart) :
    (johnsonDartFrom n t ht h2t (C, d)).symm = johnsonDartFrom n t ht h2t (C, d.symm) := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext <;> apply Subtype.ext <;> rfl

private lemma complEquivFin_congr {n t : ℕ} (ht : 0 < t) (h2t : 2 * t ≤ n)
    {C₁ C₂ : Vertex n (t - 1)} (hC : C₁ = C₂)
    {x : Fin n} (hx₁ : x ∉ C₁.1) (hx₂ : x ∉ C₂.1) :
    complEquivFin n t ht h2t C₁ ⟨x, hx₁⟩ = complEquivFin n t ht h2t C₂ ⟨x, hx₂⟩ := by
  subst hC; rfl

private lemma johnsonDart_left_inv (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (d : (johnson n t).Dart) :
    johnsonDartFrom n t ht h2t (johnsonDartTo n t ht h2t d) = d := by
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · apply Subtype.ext
    have hval : (johnsonDartFrom n t ht h2t (johnsonDartTo n t ht h2t d)).fst.1 =
        insert (uniqueDiff d.fst.1 d.snd.1 (johnson_dart_sdiff_card d)) (d.fst.1 ∩ d.snd.1) := by
      let C : Vertex n (t - 1) := ⟨d.fst.1 ∩ d.snd.1, by have := d.adj.2; omega⟩
      have hx_notC : uniqueDiff d.fst.1 d.snd.1 (johnson_dart_sdiff_card d) ∉ C.1 :=
        fun h => (Finset.mem_sdiff.mp (uniqueDiff_mem _ _ _)).2 (Finset.mem_inter.mp h).2
      change insert ((complEquivFin n t ht h2t C).symm (complEquivFin n t ht h2t C ⟨_, hx_notC⟩)).1 C.1 = _
      rw [Equiv.symm_apply_apply]
    rw [hval]
    ext z
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro (rfl | ⟨hz1, _⟩)
      · exact (Finset.mem_sdiff.mp (uniqueDiff_mem _ _ _)).1
      · exact hz1
    · intro hz1
      by_cases hz2 : z ∈ d.snd.1
      · exact Or.inr ⟨hz1, hz2⟩
      · left
        have hz : z ∈ d.fst.1 \ d.snd.1 := Finset.mem_sdiff.mpr ⟨hz1, hz2⟩
        rw [uniqueDiff_eq d.fst.1 d.snd.1 (johnson_dart_sdiff_card d), Finset.mem_singleton] at hz
        exact hz
  · apply Subtype.ext
    have hval : (johnsonDartFrom n t ht h2t (johnsonDartTo n t ht h2t d)).snd.1 =
        insert (uniqueDiff d.snd.1 d.fst.1 (johnson_dart_sdiff_card_symm d)) (d.fst.1 ∩ d.snd.1) := by
      let C : Vertex n (t - 1) := ⟨d.fst.1 ∩ d.snd.1, by have := d.adj.2; omega⟩
      have hy_notC : uniqueDiff d.snd.1 d.fst.1 (johnson_dart_sdiff_card_symm d) ∉ C.1 :=
        fun h => (Finset.mem_sdiff.mp (uniqueDiff_mem _ _ _)).2 (Finset.mem_inter.mp h).1
      change insert ((complEquivFin n t ht h2t C).symm (complEquivFin n t ht h2t C ⟨_, hy_notC⟩)).1 C.1 = _
      rw [Equiv.symm_apply_apply]
    rw [hval]
    ext z
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro (rfl | ⟨_, hz2⟩)
      · exact (Finset.mem_sdiff.mp (uniqueDiff_mem _ _ _)).1
      · exact hz2
    · intro hz2
      by_cases hz1 : z ∈ d.fst.1
      · exact Or.inr ⟨hz1, hz2⟩
      · left
        have hz : z ∈ d.snd.1 \ d.fst.1 := Finset.mem_sdiff.mpr ⟨hz2, hz1⟩
        rw [uniqueDiff_eq d.snd.1 d.fst.1 (johnson_dart_sdiff_card_symm d), Finset.mem_singleton] at hz
        exact hz

private lemma johnsonDart_right_inv (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n)
    (p : Vertex n (t - 1) × (⊤ : SimpleGraph (Fin (n - t + 1))).Dart) :
    johnsonDartTo n t ht h2t (johnsonDartFrom n t ht h2t p) = p := by
  rcases p with ⟨C, d⟩
  set eC := complEquivFin n t ht h2t
  set x := ((eC C).symm d.fst).1
  set y := ((eC C).symm d.snd).1
  have hx : x ∉ C.1 := ((eC C).symm d.fst).2
  have hy : y ∉ C.1 := ((eC C).symm d.snd).2
  have hxy : x ≠ y := fun h => d.adj ((eC C).symm.injective (Subtype.ext h))
  have hinter : insert x C.1 ∩ insert y C.1 = C.1 := by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, h2 | hz2⟩
      · exact (hxy h2).elim
      · exact (hx hz2).elim
      · exact hz
      · exact hz
    · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
  have hs1 : insert x C.1 \ insert y C.1 = {x} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | hz, _, hnc⟩
      · rfl
      · exact (hnc hz).elim
    · rintro rfl; exact ⟨Or.inl rfl, hxy, hx⟩
  have hs2 : insert y C.1 \ insert x C.1 = {y} := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | hz, _, hnc⟩
      · rfl
      · exact (hnc hz).elim
    · rintro rfl; exact ⟨Or.inl rfl, hxy.symm, hy⟩
  set jd := johnsonDartFrom n t ht h2t (C, d)
  have hfst : jd.fst.1 = insert x C.1 := rfl
  have hsnd : jd.snd.1 = insert y C.1 := rfl
  have hCeq : (⟨jd.fst.1 ∩ jd.snd.1, by have := jd.adj.2; omega⟩ : Vertex n (t - 1)) = C := by
    apply Subtype.ext
    change jd.fst.1 ∩ jd.snd.1 = C.1
    rw [hfst, hsnd, hinter]
  have hx_eq : uniqueDiff jd.fst.1 jd.snd.1 (johnson_dart_sdiff_card jd) = x :=
    uniqueDiff_eq_of_sdiff _ _ _ (by rw [hfst, hsnd, hs1])
  have hy_eq : uniqueDiff jd.snd.1 jd.fst.1 (johnson_dart_sdiff_card_symm jd) = y :=
    uniqueDiff_eq_of_sdiff _ _ _ (by rw [hfst, hsnd, hs2])
  apply Prod.ext
  · exact hCeq
  · apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change eC ⟨jd.fst.1 ∩ jd.snd.1, _⟩ ⟨uniqueDiff jd.fst.1 jd.snd.1 _, _⟩ = d.fst
      rw [complEquivFin_congr ht h2t hCeq _ (by rw [hx_eq]; exact hx)]
      have hsub : (⟨uniqueDiff jd.fst.1 jd.snd.1 (johnson_dart_sdiff_card jd),
          by rw [hx_eq]; exact hx⟩ : {z : Fin n // z ∉ C.1}) = (eC C).symm d.fst :=
        Subtype.ext hx_eq
      rw [hsub, Equiv.apply_symm_apply]
    · change eC ⟨jd.fst.1 ∩ jd.snd.1, _⟩ ⟨uniqueDiff jd.snd.1 jd.fst.1 _, _⟩ = d.snd
      rw [complEquivFin_congr ht h2t hCeq _ (by rw [hy_eq]; exact hy)]
      have hsub : (⟨uniqueDiff jd.snd.1 jd.fst.1 (johnson_dart_sdiff_card_symm jd),
          by rw [hy_eq]; exact hy⟩ : {z : Fin n // z ∉ C.1}) = (eC C).symm d.snd :=
        Subtype.ext hy_eq
      rw [hsub, Equiv.apply_symm_apply]

private noncomputable def johnsonDartEquiv (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n) :
    (johnson n t).Dart ≃ Vertex n (t - 1) × (⊤ : SimpleGraph (Fin (n - t + 1))).Dart where
  toFun := johnsonDartTo n t ht h2t
  invFun := johnsonDartFrom n t ht h2t
  left_inv := johnsonDart_left_inv n t ht h2t
  right_inv := johnsonDart_right_inv n t ht h2t

private lemma exists_rotation_complete (s : ℕ) (hs : 2 ≤ s) :
    ∃ r : Equiv.Perm (⊤ : SimpleGraph (Fin s)).Dart, isRotation (⊤ : SimpleGraph (Fin s)) r := by
  classical
  let K : SimpleGraph (Fin s) := ⊤
  have hcyc : ∀ v : Fin s, ∃ c : Equiv.Perm {d : K.Dart // d.fst = v}, ∀ x y, c.SameCycle x y := by
    intro v
    have hcard_f : 0 < Fintype.card {d : K.Dart // d.fst = v} := by
      obtain ⟨w, hw⟩ : ∃ w : Fin s, w ≠ v := by
        by_cases hv0 : v = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, fun h => by
            have := congrArg Fin.val (h.trans hv0); norm_num at this⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hv0⟩
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨(v, w), hw.symm⟩, rfl⟩⟩
    let e := Fintype.equivFin {d : K.Dart // d.fst = v}
    let m := Fintype.card {d : K.Dart // d.fst = v}
    let shift : Equiv.Perm (Fin m) :=
      { toFun := fun i => ⟨if i.val + 1 < m then i.val + 1 else 0, by have hm : 0 < m := hcard_f; split_ifs <;> omega⟩
        invFun := fun i => ⟨if i.val = 0 then m - 1 else i.val - 1, by have hi : i.val < m := i.isLt; have hm : 0 < m := hcard_f; split_ifs <;> omega⟩
        left_inv := fun i => by ext; dsimp; have hi : i.val < m := i.isLt; have hm : 0 < m := hcard_f; split_ifs at * <;> omega
        right_inv := fun i => by ext; dsimp; have hi : i.val < m := i.isLt; have hm : 0 < m := hcard_f; split_ifs at * <;> omega }
    refine ⟨e.symm.permCongr shift, fun x y => ?_⟩
    have hpow : ∀ k : ℕ, (shift ^ k) (e x) = ⟨((e x).val + k) % m, Nat.mod_lt _ hcard_f⟩ := by
      intro k
      induction k with
      | zero =>
        ext; dsimp
        exact (Nat.mod_eq_of_lt (e x).isLt).symm
      | succ k ih =>
        rw [pow_succ', mul_apply, ih]
        ext; dsimp [shift]
        have hlt : ((e x).val + k) % m < m := Nat.mod_lt _ hcard_f
        rw [show (e x).val + (k + 1) = ((e x).val + k) + 1 by omega]
        conv_rhs => rw [Nat.add_mod]
        split_ifs with h
        · have hm1 : 1 < m := by omega
          rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt h]
        · have heq : ((e x).val + k) % m + 1 = m := by omega
          by_cases hm1 : m = 1
          · rw [hm1]; simp [Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < m), heq, Nat.mod_self]
    let diff := (m + (e y).val - (e x).val) % m
    refine ⟨(diff : ℤ), ?_⟩
    rw [zpow_natCast, ← permCongr_pow e.symm shift diff]
    show e.symm ((shift ^ diff) (e x)) = y
    rw [hpow diff]
    have hmod : ((e x).val + diff) % m = (e y).val := by
      dsimp [diff]
      have hxlt := (e x).isLt
      have hylt := (e y).isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : (e x).val + (m + (e y).val - (e x).val) = m + (e y).val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hylt]
    have hfin : (⟨((e x).val + diff) % m, Nat.mod_lt _ hcard_f⟩ : Fin m) = e y := Fin.ext hmod
    rw [hfin, e.symm_apply_apply]
  choose c hc using hcyc
  let eSigma : K.Dart ≃ Σ v : Fin s, {d : K.Dart // d.fst = v} :=
    ⟨fun d => ⟨d.fst, d, rfl⟩, fun p => p.2.1, fun _ => rfl, fun ⟨v, d, h⟩ => by subst h; rfl⟩
  let rSigma : Equiv.Perm (Σ v : Fin s, {d : K.Dart // d.fst = v}) :=
    Equiv.sigmaCongrRight c
  refine ⟨eSigma.symm.permCongr rSigma, ?_⟩
  have hpow : ∀ (k : ℤ) (p : Σ v : Fin s, {d : K.Dart // d.fst = v}),
      (rSigma ^ k) p = ⟨p.1, (c p.1 ^ k) p.2⟩ := by
    intro k p
    induction k using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, mul_apply, ih, zpow_add, zpow_one, mul_apply]
      rfl
    | pred m ih =>
      have h1 : rSigma ((rSigma ^ (-(m : ℤ) - 1)) p) = ⟨p.1, (c p.1 ^ (-(m : ℤ))) p.2⟩ := by
        rw [← mul_apply, ← zpow_one_add, add_sub_cancel, ih]
      apply rSigma.injective
      rw [h1]
      change (⟨p.1, (c p.1 ^ (-(m : ℤ))) p.2⟩ : Σ v : Fin s, {d : K.Dart // d.fst = v}) =
        ⟨p.1, c p.1 ((c p.1 ^ (-(m : ℤ) - 1)) p.2)⟩
      rw [← mul_apply, ← zpow_one_add, add_sub_cancel]
  intro d₁ d₂
  constructor
  · rintro ⟨k, hk⟩
    rw [← permCongr_zpow eSigma.symm rSigma k] at hk
    have h1 : (rSigma ^ k) (eSigma d₁) = eSigma d₂ := by
      exact eSigma.symm.injective (by simpa using hk)
    rw [hpow] at h1
    exact congrArg Sigma.fst h1
  · intro hfst
    obtain ⟨k, hk⟩ := hc d₁.fst ⟨d₁, rfl⟩ ⟨d₂, hfst.symm⟩
    refine ⟨k, ?_⟩
    rw [← permCongr_zpow eSigma.symm rSigma k]
    show eSigma.symm ((rSigma ^ k) (eSigma d₁)) = d₂
    rw [hpow]
    change ((c d₁.fst ^ k) ⟨d₁, rfl⟩).1 = d₂
    rw [hk]

private lemma genus_johnson_bound (n t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ n) :
    genus n t + n.choose (t - 1) ≤
      n.choose (t - 1) * orientableGenus (⊤ : SimpleGraph (Fin (n - t + 1))) +
        (t - 1) * n.choose t + 1 := by
  classical
  let s := n - t + 1
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  let K : SimpleGraph (Fin s) := ⊤
  let J : SimpleGraph (Vertex n t) := johnson n t
  let B := Vertex n (t - 1)
  have hB_card : Fintype.card B = n.choose (t - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact card_vertex n (t - 1)
  have hV_card : Nat.card (Vertex n t) = n.choose t := card_vertex n t
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have hK_conn : K.Connected := SimpleGraph.Connected.mk fun u v => by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable huv
  have hK_dart_pos : 0 < Nat.card K.Dart := by
    rw [Nat.card_eq_fintype_card]
    have hne : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; norm_num at this
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hne⟩⟩
  have hK_set_ne : {g : ℕ | ∃ r : Equiv.Perm K.Dart, isRotation K r ∧
      2 + Nat.card K.Dart / 2 = 2 * g + Nat.card (Fin s) + faces K r}.Nonempty := by
    obtain ⟨r_any, hr_any⟩ := exists_rotation_complete s hs2
    obtain ⟨g, hg⟩ := euler_bound_and_parity K hK_conn (by simpa using hs2) hr_any
    exact ⟨g, r_any, hr_any, hg⟩
  let g₀ := orientableGenus K
  have hg₀_mem : g₀ ∈ {g : ℕ | ∃ r : Equiv.Perm K.Dart, isRotation K r ∧
      2 + Nat.card K.Dart / 2 = 2 * g + Nat.card (Fin s) + faces K r} := by
    have : g₀ = sInf {g : ℕ | ∃ r : Equiv.Perm K.Dart, isRotation K r ∧
        2 + Nat.card K.Dart / 2 = 2 * g + Nat.card (Fin s) + faces K r} := by
      dsimp [g₀, orientableGenus]; rw [if_neg hK_dart_pos.ne']
    rw [this]
    exact Nat.sInf_mem hK_set_ne
  obtain ⟨r₀, hr₀, hK_euler⟩ := hg₀_mem
  let φ : J.Dart ≃ B × K.Dart := johnsonDartEquiv n t ht h2t
  have hφ_rev : φ.permCongr (reverseDart J) = Equiv.prodCongr (Equiv.refl B) (reverseDart K) := by
    refine Equiv.ext fun ⟨C, d⟩ => ?_
    apply φ.symm.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact johnsonDartFrom_symm n t ht h2t C d
  let σ₀ : Equiv.Perm (B × K.Dart) := Equiv.prodCongr (Equiv.refl B) r₀
  let r_init : Equiv.Perm J.Dart := φ.symm.permCongr σ₀
  let eV := Fintype.equivFin (Vertex n t)
  let f : J.Dart → ℕ := fun d => (eV d.fst).val
  have hf_pres : ∀ d₁ d₂ : J.Dart, r_init.SameCycle d₁ d₂ → f d₁ = f d₂ := by
    intro d₁ d₂ hsc
    have hsc' : σ₀.SameCycle (φ d₁) (φ d₂) := by
      obtain ⟨k, hk⟩ := hsc
      refine ⟨k, ?_⟩
      rw [← permCongr_zpow φ.symm σ₀ k] at hk
      exact φ.symm.injective (by simpa [r_init] using hk)
    have hpow : ∀ (m : ℤ) (p : B × K.Dart), (σ₀ ^ m) p = (p.1, (r₀ ^ m) p.2) := by
      intro m p
      induction m using Int.induction_on with
      | zero => rfl
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, mul_apply, ih, zpow_add, zpow_one, mul_apply]
        rfl
      | pred m ih =>
        have h1 : σ₀ ((σ₀ ^ (-(m : ℤ) - 1)) p) = (p.1, (r₀ ^ (-(m : ℤ))) p.2) := by
          rw [← mul_apply, ← zpow_one_add, add_sub_cancel, ih]
        apply σ₀.injective
        rw [h1]
        change (p.1, (r₀ ^ (-(m : ℤ))) p.2) = (p.1, r₀ ((r₀ ^ (-(m : ℤ) - 1)) p.2))
        rw [← mul_apply, ← zpow_one_add, add_sub_cancel]
    have hpair : (φ d₁).1 = (φ d₂).1 ∧ r₀.SameCycle (φ d₁).2 (φ d₂).2 := by
      obtain ⟨k, hk⟩ := hsc'
      rw [hpow] at hk
      have hf := congrArg Prod.fst hk
      have hs := congrArg Prod.snd hk
      dsimp at hf hs
      exact ⟨hf, ⟨k, hs⟩⟩
    have hfst_K : (φ d₁).2.fst = (φ d₂).2.fst := (hr₀ _ _).mp hpair.2
    have hfst_J : d₁.fst = d₂.fst := by
      have hd1 : d₁ = φ.symm (φ d₁) := (φ.symm_apply_apply d₁).symm
      have hd2 : d₂ = φ.symm (φ d₂) := (φ.symm_apply_apply d₂).symm
      rw [hd1, hd2]
      rcases h1 : φ d₁ with ⟨C₁, k₁⟩
      rcases h2 : φ d₂ with ⟨C₂, k₂⟩
      rw [h1, h2] at hpair hfst_K
      rcases hpair with ⟨rfl, _⟩
      apply Subtype.ext
      change (johnsonDartFrom n t ht h2t (C₁, k₁)).fst.1 = (johnsonDartFrom n t ht h2t (C₁, k₂)).fst.1
      rw [johnsonDartFrom_fst, johnsonDartFrom_fst, hfst_K]
    simp [f, hfst_J]
  have hJ_conn : J.Connected := johnson_connected n t (by omega)
  have hJ_v2 : 2 ≤ Fintype.card (Vertex n t) := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Fintype.card_fin] using (show t ≤ n by omega))
    have hne_univ : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h
      rw [hS, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hy_ex : ∃ y : Fin n, y ∉ S := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨y, hy⟩ := hy_ex
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let T : Finset (Fin n) := insert y (S.erase x)
    have hT : T.card = t := by
      rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx, hS]
      omega
    have hST : (⟨S, hS⟩ : Vertex n t) ≠ ⟨T, hT⟩ := fun h =>
      hy (by have hval : S = T := congrArg Subtype.val h; rw [hval]; exact Finset.mem_insert_self _ _)
    exact Fintype.one_lt_card_iff.mpr ⟨⟨S, hS⟩, ⟨T, hT⟩, hST⟩
  have hf_img : (Finset.univ.image f).card = n.choose t := by
    have hsurj : Finset.univ.image f = Finset.univ.image (fun v : Vertex n t => (eV v).val) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨d, rfl⟩; exact ⟨d.fst, rfl⟩
      · rintro ⟨v, rfl⟩
        have hex : ∃ w : Vertex n t, w ≠ v := by
          by_contra hall; push Not at hall
          have := Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
          omega
        obtain ⟨w, hw⟩ := hex
        obtain ⟨p⟩ := hJ_conn v w
        cases p with
        | nil => exact (hw rfl).elim
        | @cons _ u _ hadj _ => exact ⟨⟨(v, u), hadj⟩, rfl⟩
    rw [hsurj, Finset.card_image_of_injective _ (fun a b h => eV.injective (Fin.ext h)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hV_card]
  have hcyc_init : cyc r_init = n.choose (t - 1) * s := by
    rw [cyc_congr φ.symm, cyc_prod_right, hB_card,
      cyc_isRotation_of_connected K hK_conn (by simpa using hs2) hr₀, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hbinom : n.choose (t - 1) * s = t * n.choose t := by
    have h1 := Nat.choose_succ_right_eq n (t - 1)
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1] at h1
    have hs_eq : n - (t - 1) = s := by dsimp [s]; omega
    rw [hs_eq] at h1
    linarith
  have hcount : cyc r_init = (t - 1) * n.choose t + (Finset.univ.image f).card := by
    rw [hcyc_init, hbinom, hf_img]
    have ht1 : t = (t - 1) + 1 := by omega
    calc t * n.choose t = ((t - 1) + 1) * n.choose t := by rw [← ht1]
      _ = (t - 1) * n.choose t + n.choose t := by ring
  obtain ⟨L, hL_len, hL_rot⟩ := splice_cycles r_init f ((t - 1) * n.choose t) hf_pres hcount
  let r_final := L.foldr (fun p q => Equiv.swap p.1 p.2 * q) r_init
  have hr_final : isRotation J r_final := by
    intro d₁ d₂
    rw [hL_rot d₁ d₂]
    exact ⟨fun h => eV.injective (Fin.ext h), fun h => by simp [f, h]⟩
  have hfaces_init : faces J r_init = n.choose (t - 1) * faces K r₀ := by
    unfold faces
    change cyc (r_init * reverseDart J) = _
    have h1 : φ.permCongr (r_init * reverseDart J) =
        Equiv.prodCongr (Equiv.refl B) (r₀ * reverseDart K) := by
      rw [permCongr_mul, hφ_rev]
      have hcancel : φ.permCongr r_init = σ₀ := by
        refine Equiv.ext fun p => ?_
        simp [r_init, Equiv.permCongr_apply]
      rw [hcancel]
      refine Equiv.ext fun ⟨C, d⟩ => rfl
    rw [← cyc_congr φ, h1, cyc_prod_right, hB_card]
    rfl
  have hfaces_ge : faces J r_init ≤ faces J r_final + (t - 1) * n.choose t := by
    unfold faces
    change cyc (r_init * reverseDart J) ≤ cyc (r_final * reverseDart J) + (t - 1) * n.choose t
    rw [foldr_swap_mul, ← hL_len]
    exact cyc_foldr_swap_ge L (r_init * reverseDart J)
  obtain ⟨g_final, hg_final⟩ := euler_bound_and_parity J hJ_conn hJ_v2 hr_final
  have hJ_dart : Nat.card J.Dart = n.choose (t - 1) * Nat.card K.Dart := by
    rw [Nat.card_congr φ, Nat.card_prod, Nat.card_eq_fintype_card, hB_card]
  have hJ_dart_pos : 0 < Nat.card J.Dart := by
    rw [hJ_dart]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) hK_dart_pos
  have hJ_edge : Nat.card J.Dart / 2 = n.choose (t - 1) * (Nat.card K.Dart / 2) := by
    rw [hJ_dart, card_dart_eq_two_mul_edgeFinset K]
    rw [show n.choose (t - 1) * (2 * K.edgeFinset.card) = 2 * (n.choose (t - 1) * K.edgeFinset.card) by ring]
    rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have hgenus_le : genus n t ≤ g_final := by
    unfold genus orientableGenus
    rw [if_neg hJ_dart_pos.ne']
    exact Nat.sInf_le ⟨r_final, hr_final, hg_final⟩
  have hK_v : Nat.card (Fin s) = s := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hK_v] at hK_euler
  rw [hJ_edge, hV_card] at hg_final
  have hmul_euler : n.choose (t - 1) * (2 + Nat.card K.Dart / 2) =
      n.choose (t - 1) * (2 * g₀ + s + faces K r₀) := congrArg (n.choose (t - 1) * ·) hK_euler
  have h2g : 2 * g_final + 2 * n.choose (t - 1) ≤
      2 * (n.choose (t - 1) * g₀ + (t - 1) * n.choose t + 1) := by
    linarith [hfaces_init, hfaces_ge, hbinom, hmul_euler, hg_final]
  dsimp only [g₀, K, s] at h2g
  omega

end JohnsonGluing

end MO106746H3

theorem OMA.solution : OMA.R_mo_106746_R1.H3 := by
  intro n k hk
  dsimp only
  intro ht
  rcases le_total k (n - k) with hle | hle
  · have hmin : min k (n - k) = k := min_eq_left hle
    rw [hmin] at ht ⊢
    exact MO106746H3.genus_johnson_bound n k ht (by omega)
  · have hmin : min k (n - k) = n - k := min_eq_right hle
    rw [hmin] at ht ⊢
    have hsym : genus n k = genus n (n - k) :=
      MO106746H3.orientableGenus_congr (MO106746H3.johnsonComplIso n k hk)
    rw [hsym]
    exact MO106746H3.genus_johnson_bound n (n - k) ht (by omega)
