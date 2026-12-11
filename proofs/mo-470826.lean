import OMAStatements.S_mo_470826

namespace OMA.P_mo_470826

open OMA.S_mo_470826

private theorem perm_inv_apply {α : Type*} (g : Equiv.Perm α) (x : α) :
    g⁻¹ (g x) = x := g.symm_apply_apply x

private theorem perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) :
    g (g⁻¹ x) = x := g.apply_symm_apply x

/-! ### Helper 1: Free finite group actions and fixed-point-free involutions -/

private theorem card_dvd_of_free_action {X : Type*} [Fintype X] [DecidableEq X]
    (N : Finset (Equiv.Perm X))
    (h1 : (1 : Equiv.Perm X) ∈ N)
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N)
    (hinv : ∀ a ∈ N, a⁻¹ ∈ N) :
    ∀ k : ℕ, ∀ S : Finset X, S.card = k →
      (∀ h ∈ N, ∀ z ∈ S, h z ∈ S) →
      (∀ h ∈ N, ∀ z ∈ S, h z = z → h = 1) →
      N.card ∣ S.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSk hinvS hfree
    by_cases hS : S = ∅
    · subst hS; simp
    · rcases Finset.nonempty_iff_ne_empty.2 hS with ⟨z, hzS⟩
      let O : Finset X := N.image (fun h => h z)
      have hOsub : O ⊆ S := by
        intro w hw
        rcases Finset.mem_image.1 hw with ⟨h, hhN, rfl⟩
        exact hinvS h hhN z hzS
      have hOcard : O.card = N.card := by
        refine Finset.card_image_of_injOn ?_
        intro h₁ hh₁ h₂ hh₂ heq
        have hfix : (h₂⁻¹ * h₁) z = z := by
          change h₂⁻¹ (h₁ z) = z
          have heq' : h₁ z = h₂ z := heq
          rw [heq']
          exact perm_inv_apply h₂ z
        have h1eq : h₂⁻¹ * h₁ = 1 :=
          hfree (h₂⁻¹ * h₁) (hmul _ (hinv h₂ hh₂) _ hh₁) z hzS hfix
        calc h₁ = h₂ * (h₂⁻¹ * h₁) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = h₂ * 1 := by rw [h1eq]
          _ = h₂ := mul_one h₂
      have hzO : z ∈ O := Finset.mem_image.2 ⟨1, h1, rfl⟩
      have hOpos : 0 < O.card := Finset.card_pos.2 ⟨z, hzO⟩
      have hdiff_lt : (S \ O).card < k := by
        have hsum := Finset.card_sdiff_add_card_eq_card hOsub
        omega
      have hinvDiff : ∀ h ∈ N, ∀ w ∈ S \ O, h w ∈ S \ O := by
        intro h hhN w hw
        rw [Finset.mem_sdiff] at hw ⊢
        refine ⟨hinvS h hhN w hw.1, ?_⟩
        intro hmem
        rcases Finset.mem_image.1 hmem with ⟨h', hh'N, heq⟩
        apply hw.2
        refine Finset.mem_image.2 ⟨h⁻¹ * h', hmul _ (hinv h hhN) _ hh'N, ?_⟩
        change h⁻¹ (h' z) = w
        rw [heq]
        exact perm_inv_apply h w
      have hfreeDiff : ∀ h ∈ N, ∀ w ∈ S \ O, h w = w → h = 1 :=
        fun h hhN w hw => hfree h hhN w (Finset.mem_sdiff.1 hw).1
      have hdvd_diff : N.card ∣ (S \ O).card :=
        ih (S \ O).card hdiff_lt (S \ O) rfl hinvDiff hfreeDiff
      have hsum : (S \ O).card + N.card = S.card := by
        rw [← hOcard]
        exact Finset.card_sdiff_add_card_eq_card hOsub
      rw [← hsum]
      exact Nat.dvd_add hdvd_diff (dvd_refl N.card)

private theorem two_dvd_of_fpf_involution {α : Type*} [DecidableEq α]
    (f : α → α) :
    ∀ k : ℕ, ∀ S : Finset α, S.card = k →
      (∀ z ∈ S, f z ∈ S) →
      (∀ z ∈ S, f (f z) = z) →
      (∀ z ∈ S, f z ≠ z) →
      2 ∣ S.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hSk hinv hvol hfpf
    by_cases hS : S = ∅
    · subst hS; simp
    · rcases Finset.nonempty_iff_ne_empty.2 hS with ⟨z, hzS⟩
      let P : Finset α := {z, f z}
      have hPsub : P ⊆ S := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw'
        · exact hzS
        · rw [Finset.mem_singleton.1 hw']; exact hinv z hzS
      have hPcard : P.card = 2 := Finset.card_pair (hfpf z hzS).symm
      have hdiff_lt : (S \ P).card < k := by
        have hsum := Finset.card_sdiff_add_card_eq_card hPsub
        omega
      have hinvDiff : ∀ w ∈ S \ P, f w ∈ S \ P := by
        intro w hw
        rw [Finset.mem_sdiff] at hw ⊢
        refine ⟨hinv w hw.1, ?_⟩
        intro hmem
        apply hw.2
        rcases Finset.mem_insert.1 hmem with heq | hmem'
        · have : w = f z := by rw [← hvol w hw.1, heq]
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have heq : f w = f z := Finset.mem_singleton.1 hmem'
          have : w = z := by rw [← hvol w hw.1, heq, hvol z hzS]
          rw [this]; exact Finset.mem_insert_self _ _
      have hdvd_diff : 2 ∣ (S \ P).card :=
        ih (S \ P).card hdiff_lt (S \ P) rfl hinvDiff
          (fun w hw => hvol w (Finset.mem_sdiff.1 hw).1)
          (fun w hw => hfpf w (Finset.mem_sdiff.1 hw).1)
      have hsum : (S \ P).card + 2 = S.card := by
        rw [← hPcard]
        exact Finset.card_sdiff_add_card_eq_card hPsub
      rw [← hsum]
      exact Nat.dvd_add hdvd_diff (dvd_refl 2)

private theorem semireg_eq_of_apply_eq {X : Type*} [Fintype X] [DecidableEq X]
    {N : Finset (Equiv.Perm X)} {x y : X}
    (hmul : ∀ a ∈ N, ∀ b ∈ N, a * b ∈ N)
    (hinv : ∀ a ∈ N, a⁻¹ ∈ N)
    (hsemi : ActsSemiregularlyOff N x)
    (hyx : y ≠ x) {h₁ h₂ : Equiv.Perm X}
    (hh₁ : h₁ ∈ N) (hh₂ : h₂ ∈ N) (heq : h₁ y = h₂ y) : h₁ = h₂ := by
  have hfix : (h₂⁻¹ * h₁) y = y := by
    change h₂⁻¹ (h₁ y) = y
    rw [heq]
    exact perm_inv_apply h₂ y
  have h1eq : h₂⁻¹ * h₁ = 1 := hsemi _ (hmul _ (hinv h₂ hh₂) _ hh₁) y hyx hfix
  calc h₁ = h₂ * (h₂⁻¹ * h₁) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = h₂ * 1 := by rw [h1eq]
    _ = h₂ := mul_one h₂

private theorem card_biUnion_const {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (c : ℕ)
    (hdisj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ≠ a₂ → Disjoint (f a₁) (f a₂))
    (hcard : ∀ a ∈ s, (f a).card = c) :
    (s.biUnion f).card = s.card * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.card_union_of_disjoint, Finset.card_insert_of_notMem ha]
    · rw [hcard a (Finset.mem_insert_self _ _), ih]
      · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · intro x hx y hy hxy
        exact hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      · intro x hx
        exact hcard x (Finset.mem_insert_of_mem hx)
    · rw [Finset.disjoint_left]
      intro b hba hbs
      rcases Finset.mem_biUnion.1 hbs with ⟨a', ha', hba'⟩
      have hne : a ≠ a' := fun h => ha (h ▸ ha')
      exact Finset.disjoint_left.1
        (hdisj a (Finset.mem_insert_self _ _) a' (Finset.mem_insert_of_mem ha') hne) hba hba'

/-! ### Part 1: Divisibility, Parity, TI Property & Conjugate Counting -/

private theorem part1_div_ti_count {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x : X) (N : Finset (Equiv.Perm X))
    (hcard : 3 ≤ Fintype.card X)
    (h2t : IsDoublyTransitive G)
    (hN : IsAbelianNormalInStab G x N)
    (hsemi : ActsSemiregularlyOff N x) :
    N.card ∣ Fintype.card X - 1 ∧
    (Fintype.card X % 2 = 0 → N.card % 2 = 1) ∧
    (∀ g ∈ G.carrier, g x ≠ x → N ∩ conjSubgroup g N = {1}) ∧
    Fintype.card X * (N.card - 1) + 1 ≤ G.carrier.card := by
  rcases hN with ⟨h1N, hNsub, hNmul, hNinv, _, _⟩
  have hNfix : ∀ h ∈ N, h x = x := fun h hh => (Finset.mem_filter.1 (hNsub hh)).2
  have hdvd : N.card ∣ Fintype.card X - 1 := by
    let S : Finset X := Finset.univ.erase x
    have hScard : S.card = Fintype.card X - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    rw [← hScard]
    refine card_dvd_of_free_action N h1N hNmul hNinv S.card S rfl ?_ ?_
    · intro h hhN z hzS
      rw [Finset.mem_erase] at hzS ⊢
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      apply hzS.1
      have : h z = h x := by rw [heq, hNfix h hhN]
      exact h.injective this
    · intro h hhN z hzS hfix
      exact hsemi h hhN z (Finset.mem_erase.1 hzS).1 hfix
  have hodd : Fintype.card X % 2 = 0 → N.card % 2 = 1 := by
    intro heven
    rcases hdvd with ⟨q, hq⟩
    have hmul_mod : (N.card * q) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hmul_mod
    have hmod_lt : N.card % 2 < 2 := Nat.mod_lt _ (by omega)
    have hq_lt : q % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h0 : N.card % 2 = 0
    · rw [h0, Nat.zero_mul] at hmul_mod; omega
    · omega
  have hTI : ∀ g ∈ G.carrier, g x ≠ x → N ∩ conjSubgroup g N = {1} := by
    intro g _ hgx
    ext k
    simp only [Finset.mem_inter, conjSubgroup, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨hkN, h, hhN, rfl⟩
      have hfix : (g * h * g⁻¹) (g x) = g x := by
        change g (h (g⁻¹ (g x))) = g x
        rw [perm_inv_apply, hNfix h hhN]
      exact hsemi (g * h * g⁻¹) hkN (g x) hgx hfix
    · rintro rfl
      refine ⟨h1N, 1, h1N, ?_⟩
      rw [mul_one, mul_inv_cancel]
  have hcount : Fintype.card X * (N.card - 1) + 1 ≤ G.carrier.card := by
    have hex_other : ∀ a : X, ∃ b : X, b ≠ a := by
      intro a
      have hpos : 0 < (Finset.univ.erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        omega
      rcases Finset.card_pos.1 hpos with ⟨b, hb⟩
      exact ⟨b, (Finset.mem_erase.1 hb).1⟩
    have hex_trans : ∀ y : X, ∃ g ∈ G.carrier, g x = y := by
      intro y
      rcases hex_other x with ⟨x2, hx2⟩
      rcases hex_other y with ⟨y2, hy2⟩
      rcases h2t x x2 y y2 hx2.symm hy2.symm with ⟨g, hgG, hgx, _⟩
      exact ⟨g, hgG, hgx⟩
    let gy : X → Equiv.Perm X := fun y => Classical.choose (hex_trans y)
    have hgyG : ∀ y : X, gy y ∈ G.carrier := fun y => (Classical.choose_spec (hex_trans y)).1
    have hgyx : ∀ y : X, gy y x = y := fun y => (Classical.choose_spec (hex_trans y)).2
    let Ny : X → Finset (Equiv.Perm X) := fun y => (conjSubgroup (gy y) N).erase 1
    have hNy_card : ∀ y : X, (Ny y).card = N.card - 1 := by
      intro y
      have h1mem : (1 : Equiv.Perm X) ∈ conjSubgroup (gy y) N :=
        Finset.mem_image.2 ⟨1, h1N, by rw [mul_one, mul_inv_cancel]⟩
      have hconj_card : (conjSubgroup (gy y) N).card = N.card := by
        refine Finset.card_image_of_injOn ?_
        intro h₁ _ h₂ _ heq
        have h1' : gy y * h₁ = gy y * h₂ := mul_right_cancel heq
        exact mul_left_cancel h1'
      rw [Finset.card_erase_of_mem h1mem, hconj_card]
    have hNy_sub : ∀ y : X, Ny y ⊆ G.carrier.erase 1 := by
      intro y k hk
      rw [Finset.mem_erase] at hk ⊢
      refine ⟨hk.1, ?_⟩
      rcases Finset.mem_image.1 hk.2 with ⟨h, hhN, rfl⟩
      have hhG : h ∈ G.carrier := (Finset.mem_filter.1 (hNsub hhN)).1
      exact G.mul_mem _ _ (G.mul_mem _ _ (hgyG y) hhG) (G.inv_mem _ (hgyG y))
    have hNy_disj : ∀ y₁ ∈ (Finset.univ : Finset X), ∀ y₂ ∈ (Finset.univ : Finset X),
        y₁ ≠ y₂ → Disjoint (Ny y₁) (Ny y₂) := by
      intro y₁ _ y₂ _ hne
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_erase] at hk1 hk2
      rcases Finset.mem_image.1 hk1.2 with ⟨h₁, hh₁N, rfl⟩
      rcases Finset.mem_image.1 hk2.2 with ⟨h₂, hh₂N, heq⟩
      let g := (gy y₁)⁻¹ * gy y₂
      have hgG : g ∈ G.carrier := G.mul_mem _ _ (G.inv_mem _ (hgyG y₁)) (hgyG y₂)
      have hgx : g x ≠ x := by
        intro hfix
        apply hne
        have : gy y₂ x = gy y₁ x := by
          change (gy y₁)⁻¹ (gy y₂ x) = x at hfix
          conv_rhs => rw [← hfix]
          exact (perm_apply_inv (gy y₁) (gy y₂ x)).symm
        rw [hgyx y₂, hgyx y₁] at this
        exact this.symm
      have hmem : h₁ ∈ N ∩ conjSubgroup g N := by
        rw [Finset.mem_inter]
        refine ⟨hh₁N, Finset.mem_image.2 ⟨h₂, hh₂N, ?_⟩⟩
        have hmul_eq : g * h₂ * g⁻¹ = (gy y₁)⁻¹ * (gy y₂ * h₂ * (gy y₂)⁻¹) * gy y₁ := by
          simp only [g, mul_inv_rev, inv_inv, mul_assoc]
        rw [hmul_eq, heq]
        simp [mul_assoc]
      rw [hTI g hgG hgx, Finset.mem_singleton] at hmem
      apply hk1.1
      rw [hmem, mul_one, mul_inv_cancel]
    have hbi_sub : Finset.univ.biUnion Ny ⊆ G.carrier.erase 1 := by
      intro k hk
      rcases Finset.mem_biUnion.1 hk with ⟨y, _, hky⟩
      exact hNy_sub y hky
    have hbi_card : (Finset.univ.biUnion Ny).card = Fintype.card X * (N.card - 1) := by
      rw [card_biUnion_const Finset.univ Ny (N.card - 1) hNy_disj (fun y _ => hNy_card y),
        Finset.card_univ]
    have hle : Fintype.card X * (N.card - 1) ≤ (G.carrier.erase 1).card := by
      rw [← hbi_card]
      exact Finset.card_le_card hbi_sub
    rw [Finset.card_erase_of_mem G.one_mem] at hle
    have hGpos : 1 ≤ G.carrier.card := Finset.card_pos.2 ⟨1, G.one_mem⟩
    omega
  exact ⟨hdvd, hodd, hTI, hcount⟩

/-! ### Part 2: Regular Case — Semidirect Product, Self-Centralization & Fixed-Point Formula -/

private theorem part2_regular {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x : X) (N : Finset (Equiv.Perm X))
    (hcard : 3 ≤ Fintype.card X)
    (hN : IsAbelianNormalInStab G x N)
    (hreg : ActsRegularlyOff N x) :
    (∀ y : X, y ≠ x →
      (pointStab G x).card = N.card * (twoPointStab G x y).card ∧
      N ∩ twoPointStab G x y = {1} ∧
      ∀ g ∈ twoPointStab G x y,
        (fixSet g).card = 1 + (N.filter (fun h => g * h * g⁻¹ = h)).card) ∧
    (∀ g ∈ pointStab G x, (∀ h ∈ N, g * h = h * g) → g ∈ N) := by
  rcases hN with ⟨h1N, hNsub, hNmul, hNinv, hNab, hNnorm⟩
  rcases hreg with ⟨hsemi, htrans⟩
  have hNfix : ∀ h ∈ N, h x = x := fun h hh => (Finset.mem_filter.1 (hNsub hh)).2
  have hpart_y : ∀ y : X, y ≠ x →
      (pointStab G x).card = N.card * (twoPointStab G x y).card ∧
      N ∩ twoPointStab G x y = {1} ∧
      ∀ g ∈ twoPointStab G x y,
        (fixSet g).card = 1 + (N.filter (fun h => g * h * g⁻¹ = h)).card := by
    intro y hyx
    have hinter : N ∩ twoPointStab G x y = {1} := by
      ext h
      simp only [Finset.mem_inter, twoPointStab, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hhN, _, _, hhy⟩
        exact hsemi h hhN y hyx hhy
      · rintro rfl
        exact ⟨h1N, G.one_mem, rfl, rfl⟩
    have hfactor : (pointStab G x).card = N.card * (twoPointStab G x y).card := by
      let coset : Equiv.Perm X → Finset (Equiv.Perm X) := fun k => N.image (fun h => h * k)
      have hbij : pointStab G x = (twoPointStab G x y).biUnion coset := by
        ext g
        simp only [Finset.mem_biUnion, coset, Finset.mem_image]
        constructor
        · intro hg
          have hgG : g ∈ G.carrier := (Finset.mem_filter.1 hg).1
          have hgx : g x = x := (Finset.mem_filter.1 hg).2
          have hgy_ne : g y ≠ x := by
            intro heq
            apply hyx
            exact g.injective (heq.trans hgx.symm)
          rcases htrans y (g y) hyx hgy_ne with ⟨h, hhN, hhy⟩
          have hhG : h ∈ G.carrier := (Finset.mem_filter.1 (hNsub hhN)).1
          refine ⟨h⁻¹ * g, ?_, h, hhN, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
          rw [twoPointStab, Finset.mem_filter]
          refine ⟨G.mul_mem _ _ (G.inv_mem _ hhG) hgG, ?_, ?_⟩
          · change h⁻¹ (g x) = x
            rw [hgx]
            conv_lhs => rw [← hNfix h hhN]
            exact perm_inv_apply h x
          · change h⁻¹ (g y) = y
            rw [← hhy]
            exact perm_inv_apply h y
        · rintro ⟨k, hk, h, hhN, rfl⟩
          rw [twoPointStab, Finset.mem_filter] at hk
          have hhG : h ∈ G.carrier := (Finset.mem_filter.1 (hNsub hhN)).1
          rw [pointStab, Finset.mem_filter]
          refine ⟨G.mul_mem _ _ hhG hk.1, ?_⟩
          change h (k x) = x
          rw [hk.2.1, hNfix h hhN]
      have hdisj : ∀ k₁ ∈ twoPointStab G x y, ∀ k₂ ∈ twoPointStab G x y,
          k₁ ≠ k₂ → Disjoint (coset k₁) (coset k₂) := by
        intro k₁ hk₁ k₂ hk₂ hne
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        rcases Finset.mem_image.1 hg1 with ⟨h₁, hh₁N, rfl⟩
        rcases Finset.mem_image.1 hg2 with ⟨h₂, hh₂N, heq⟩
        have hrel : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
          calc h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by simp [mul_assoc]
            _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by rw [← heq]
            _ = k₂ * k₁⁻¹ := by simp
        have hk1G : k₁ ∈ G.carrier := (Finset.mem_filter.1 hk₁).1
        have hk2G : k₂ ∈ G.carrier := (Finset.mem_filter.1 hk₂).1
        have hk1x : k₁ x = x := (Finset.mem_filter.1 hk₁).2.1
        have hk1y : k₁ y = y := (Finset.mem_filter.1 hk₁).2.2
        have hk2x : k₂ x = x := (Finset.mem_filter.1 hk₂).2.1
        have hk2y : k₂ y = y := (Finset.mem_filter.1 hk₂).2.2
        have hmem_inter : k₂ * k₁⁻¹ ∈ N ∩ twoPointStab G x y := by
          rw [Finset.mem_inter]
          refine ⟨?_, ?_⟩
          · rw [← hrel]
            exact hNmul _ (hNinv h₂ hh₂N) _ hh₁N
          · rw [twoPointStab, Finset.mem_filter]
            refine ⟨G.mul_mem _ _ hk2G (G.inv_mem _ hk1G), ?_, ?_⟩
            · change k₂ (k₁⁻¹ x) = x
              have : k₁⁻¹ x = x := by conv_lhs => rw [← hk1x]; exact perm_inv_apply k₁ x
              rw [this, hk2x]
            · change k₂ (k₁⁻¹ y) = y
              have : k₁⁻¹ y = y := by conv_lhs => rw [← hk1y]; exact perm_inv_apply k₁ y
              rw [this, hk2y]
        rw [hinter, Finset.mem_singleton] at hmem_inter
        apply hne
        have := congrArg (fun t => t * k₁) hmem_inter
        simpa [mul_assoc] using this.symm
      have hcoset_card : ∀ k ∈ twoPointStab G x y, (coset k).card = N.card := by
        intro k _
        refine Finset.card_image_of_injOn ?_
        intro h₁ _ h₂ _ heq
        exact mul_right_cancel heq
      rw [hbij, card_biUnion_const (twoPointStab G x y) coset N.card hdisj hcoset_card, Nat.mul_comm]
    have hfix_card : ∀ g ∈ twoPointStab G x y,
        (fixSet g).card = 1 + (N.filter (fun h => g * h * g⁻¹ = h)).card := by
      intro g hg
      have hgG : g ∈ G.carrier := (Finset.mem_filter.1 hg).1
      have hgx : g x = x := (Finset.mem_filter.1 hg).2.1
      have hgy : g y = y := (Finset.mem_filter.1 hg).2.2
      have hgStab : g ∈ pointStab G x := Finset.mem_filter.2 ⟨hgG, hgx⟩
      have hx_mem : x ∈ fixSet g := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgx⟩
      have hbij : (fixSet g).erase x =
          (N.filter (fun h => g * h * g⁻¹ = h)).image (fun h => h y) := by
        ext z
        simp only [Finset.mem_erase, fixSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hzx, hgz⟩
          rcases htrans y z hyx hzx with ⟨h, hhN, rfl⟩
          refine ⟨h, ⟨hhN, ?_⟩, rfl⟩
          have hconjN : g * h * g⁻¹ ∈ N := hNnorm g hgStab h hhN
          have hfix_y : (g * h * g⁻¹) y = h y := by
            change g (h (g⁻¹ y)) = h y
            have : g⁻¹ y = y := by
              conv_lhs => rw [← hgy]
              exact perm_inv_apply g y
            rw [this, hgz]
          exact semireg_eq_of_apply_eq hNmul hNinv hsemi hyx hconjN hhN hfix_y
        · rintro ⟨h, ⟨hhN, hcomm⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · intro heq
            apply hyx
            exact h.injective (heq.trans (hNfix h hhN).symm)
          · have h1 : (g * h * g⁻¹) y = h y := by rw [hcomm]
            change g (h (g⁻¹ y)) = h y at h1
            have : g⁻¹ y = y := by
              conv_lhs => rw [← hgy]
              exact perm_inv_apply g y
            rw [this] at h1
            exact h1
      have hinj : Set.InjOn (fun h : Equiv.Perm X => h y)
          ((N.filter (fun h => g * h * g⁻¹ = h) : Finset _) : Set _) := by
        intro h₁ hh₁ h₂ hh₂ heq
        exact semireg_eq_of_apply_eq hNmul hNinv hsemi hyx
          (Finset.mem_filter.1 hh₁).1 (Finset.mem_filter.1 hh₂).1 heq
      have hcard_er : ((fixSet g).erase x).card = (fixSet g).card - 1 :=
        Finset.card_erase_of_mem hx_mem
      have hpos : 1 ≤ (fixSet g).card := Finset.card_pos.2 ⟨x, hx_mem⟩
      rw [hbij, Finset.card_image_of_injOn hinj] at hcard_er
      omega
    exact ⟨hfactor, hinter, hfix_card⟩
  have hself_cent : ∀ g ∈ pointStab G x, (∀ h ∈ N, g * h = h * g) → g ∈ N := by
    intro g hg hcomm
    have hpos : 0 < (Finset.univ.erase x).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
    rcases Finset.card_pos.1 hpos with ⟨y, hy⟩
    have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
    have hgx : g x = x := (Finset.mem_filter.1 hg).2
    have hgy_ne : g y ≠ x := by
      intro heq; apply hyx; exact g.injective (heq.trans hgx.symm)
    rcases htrans y (g y) hyx hgy_ne with ⟨h, hhN, hhy⟩
    let k := h⁻¹ * g
    have hky : k y = y := by
      change h⁻¹ (g y) = y
      rw [← hhy]; exact perm_inv_apply h y
    have hkx : k x = x := by
      change h⁻¹ (g x) = x
      rw [hgx]; conv_lhs => rw [← hNfix h hhN]
      exact perm_inv_apply h x
    have hk_comm : ∀ m ∈ N, k * m = m * k := by
      intro m hmN
      have h1 : h * m = m * h := hNab h hhN m hmN
      have h2 : h⁻¹ * m = m * h⁻¹ := by
        calc h⁻¹ * m = h⁻¹ * (m * h) * h⁻¹ := by simp [mul_assoc]
          _ = h⁻¹ * (h * m) * h⁻¹ := by rw [← h1]
          _ = m * h⁻¹ := by simp
      calc k * m = h⁻¹ * (g * m) := by simp [k, mul_assoc]
        _ = h⁻¹ * (m * g) := by rw [hcomm m hmN]
        _ = (h⁻¹ * m) * g := by simp [mul_assoc]
        _ = (m * h⁻¹) * g := by rw [h2]
        _ = m * k := by simp [k, mul_assoc]
    have hk_one : k = 1 := by
      ext z
      by_cases hzx : z = x
      · subst hzx; exact hkx
      · rcases htrans y z hyx hzx with ⟨m, hmN, rfl⟩
        change (k * m) y = m y
        rw [hk_comm m hmN]
        change m (k y) = m y
        rw [hky]
    have hge : g = h := by
      calc g = h * k := by simp [k]
        _ = h * 1 := by rw [hk_one]
        _ = h := mul_one h
    rw [hge]
    exact hhN
  exact ⟨hpart_y, hself_cent⟩

/-! ### Part 3: Involution Fixed-Point Parity & Inversion Theorem -/

private theorem part3_involutions {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x : X) (N : Finset (Equiv.Perm X))
    (hcard : 3 ≤ Fintype.card X)
    (h2t : IsDoublyTransitive G)
    (hN : IsAbelianNormalInStab G x N)
    (hsemi : ActsSemiregularlyOff N x)
    (heven : Fintype.card X % 2 = 0) :
    (∀ t ∈ G.carrier, t ≠ 1 → t * t = 1 → (fixSet t).card % 2 = 0 ∧ t ∉ N) ∧
    (ActsRegularlyOff N x →
      ∀ t ∈ pointStab G x, t ≠ 1 → t * t = 1 → (fixSet t).card ≤ 2 →
        (fixSet t).card = 2 ∧ ∀ h ∈ N, t * h * t⁻¹ = h⁻¹) := by
  have hNodd : N.card % 2 = 1 := (part1_div_ti_count G x N hcard h2t hN hsemi).2.1 heven
  rcases hN with ⟨h1N, hNsub, hNmul, hNinv, hNab, hNnorm⟩
  have hpart_a : ∀ t ∈ G.carrier, t ≠ 1 → t * t = 1 → (fixSet t).card % 2 = 0 ∧ t ∉ N := by
    intro t _ htne ht2
    have hfix_even : (fixSet t).card % 2 = 0 := by
      let S : Finset X := Finset.univ \ fixSet t
      have h2dvd : 2 ∣ S.card := by
        refine two_dvd_of_fpf_involution (fun z => t z) S.card S rfl ?_ ?_ ?_
        · intro z hz
          rw [Finset.mem_sdiff, fixSet, Finset.mem_filter] at hz ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hfix
          apply hz.2
          refine ⟨Finset.mem_univ _, ?_⟩
          exact t.injective hfix.2
        · intro z _
          change (t * t) z = z
          rw [ht2]; rfl
        · intro z hz
          rw [Finset.mem_sdiff, fixSet, Finset.mem_filter] at hz
          intro hfix
          exact hz.2 ⟨Finset.mem_univ _, hfix⟩
      have hsum : S.card + (fixSet t).card = Fintype.card X := by
        rw [← Finset.card_univ]
        exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
      rcases h2dvd with ⟨q, hq⟩
      omega
    have htnotN : t ∉ N := by
      intro htN
      have h2dvdN : 2 ∣ N.card := by
        refine two_dvd_of_fpf_involution (fun h => t * h) N.card N rfl ?_ ?_ ?_
        · intro h hhN; exact hNmul t htN h hhN
        · intro h _; rw [← mul_assoc, ht2, one_mul]
        · intro h _ heq
          apply htne
          have := congrArg (fun s => s * h⁻¹) heq
          simpa [mul_assoc] using this
      rcases h2dvdN with ⟨q, hq⟩
      omega
    exact ⟨hfix_even, htnotN⟩
  have hpart_b : ActsRegularlyOff N x →
      ∀ t ∈ pointStab G x, t ≠ 1 → t * t = 1 → (fixSet t).card ≤ 2 →
        (fixSet t).card = 2 ∧ ∀ h ∈ N, t * h * t⁻¹ = h⁻¹ := by
    intro hreg t htStab htne ht2 hle2
    have htG : t ∈ G.carrier := (Finset.mem_filter.1 htStab).1
    have htx : t x = x := (Finset.mem_filter.1 htStab).2
    have hfeven : (fixSet t).card % 2 = 0 := (hpart_a t htG htne ht2).1
    have hxmem : x ∈ fixSet t := Finset.mem_filter.2 ⟨Finset.mem_univ _, htx⟩
    have hfpos : 1 ≤ (fixSet t).card := Finset.card_pos.2 ⟨x, hxmem⟩
    have hfeq2 : (fixSet t).card = 2 := by omega
    have her_pos : 0 < ((fixSet t).erase x).card := by
      rw [Finset.card_erase_of_mem hxmem]; omega
    rcases Finset.card_pos.1 her_pos with ⟨y, hy⟩
    have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
    have hty : t y = y := (Finset.mem_filter.1 (Finset.mem_erase.1 hy).2).2
    have ht2pt : t ∈ twoPointStab G x y := Finset.mem_filter.2 ⟨htG, htx, hty⟩
    have hfix_formula := (part2_regular G x N hcard
      ⟨h1N, hNsub, hNmul, hNinv, hNab, hNnorm⟩ hreg).1 y hyx
    have hcent_card : (N.filter (fun h => t * h * t⁻¹ = h)).card = 1 := by
      have hf := hfix_formula.2.2 t ht2pt
      omega
    have hcent_triv : ∀ h ∈ N, t * h * t⁻¹ = h → h = 1 := by
      intro h hhN hcomm
      have h1mem : (1 : Equiv.Perm X) ∈ N.filter (fun h => t * h * t⁻¹ = h) :=
        Finset.mem_filter.2 ⟨h1N, by rw [mul_one, mul_inv_cancel]⟩
      have hhmem : h ∈ N.filter (fun h => t * h * t⁻¹ = h) :=
        Finset.mem_filter.2 ⟨hhN, hcomm⟩
      have hsub : ({1} : Finset (Equiv.Perm X)) ⊆ N.filter (fun h => t * h * t⁻¹ = h) :=
        Finset.singleton_subset_iff.2 h1mem
      have heq_set : N.filter (fun h => t * h * t⁻¹ = h) = {1} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton, hcent_card])).symm
      rw [heq_set, Finset.mem_singleton] at hhmem
      exact hhmem
    have htinv_eq : t⁻¹ = t := by
      calc t⁻¹ = t⁻¹ * (t * t) := by rw [ht2, mul_one]
        _ = t := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    let ψ : Equiv.Perm X → Equiv.Perm X := fun h => h * (t * h⁻¹ * t⁻¹)
    have hψ_sub : N.image ψ ⊆ N := by
      intro m hm
      rcases Finset.mem_image.1 hm with ⟨h, hhN, rfl⟩
      exact hNmul h hhN _ (hNnorm t htStab h⁻¹ (hNinv h hhN))
    have hψ_inj : Set.InjOn ψ (N : Set _) := by
      intro h₁ hh₁ h₂ hh₂ heq
      have h1N' : h₁ ∈ N := hh₁
      have h2N' : h₂ ∈ N := hh₂
      have hconj1 : t * h₁⁻¹ * t⁻¹ ∈ N := hNnorm t htStab h₁⁻¹ (hNinv h₁ h1N')
      have hconj2 : t * h₂⁻¹ * t⁻¹ ∈ N := hNnorm t htStab h₂⁻¹ (hNinv h₂ h2N')
      have hfix12 : t * (h₁ * h₂⁻¹) * t⁻¹ = h₁ * h₂⁻¹ := by
        have hstep1 : h₁ * (t * h₁⁻¹ * t⁻¹) = h₂ * (t * h₂⁻¹ * t⁻¹) := heq
        have hinv1 : (t * h₁⁻¹ * t⁻¹)⁻¹ = t * h₁ * t⁻¹ := by simp [mul_assoc]
        have hinv2 : (t * h₂⁻¹ * t⁻¹)⁻¹ = t * h₂ * t⁻¹ := by simp [mul_assoc]
        have hstep2 : h₁ * h₂⁻¹ = (t * h₂⁻¹ * t⁻¹) * (t * h₁ * t⁻¹) := by
          calc h₁ * h₂⁻¹
              = (h₁ * (t * h₁⁻¹ * t⁻¹)) * (t * h₁ * t⁻¹) * h₂⁻¹ := by simp [mul_assoc]
            _ = (h₂ * (t * h₂⁻¹ * t⁻¹)) * (t * h₁ * t⁻¹) * h₂⁻¹ := by rw [hstep1]
            _ = h₂ * ((t * h₂⁻¹ * t⁻¹) * (t * h₁ * t⁻¹)) * h₂⁻¹ := by simp [mul_assoc]
            _ = ((t * h₂⁻¹ * t⁻¹) * (t * h₁ * t⁻¹)) * h₂ * h₂⁻¹ := by
                rw [hNab h₂ h2N' _ (hNmul _ hconj2 _ (hNnorm t htStab h₁ h1N'))]
            _ = (t * h₂⁻¹ * t⁻¹) * (t * h₁ * t⁻¹) := by simp [mul_assoc]
        have hstep3 : (t * h₂⁻¹ * t⁻¹) * (t * h₁ * t⁻¹) = t * (h₂⁻¹ * h₁) * t⁻¹ := by
          simp [mul_assoc]
        exact (hstep2.trans (hstep3.trans (by rw [hNab h₂⁻¹ (hNinv h₂ h2N') h₁ h1N']))).symm
      have h12 : h₁ * h₂⁻¹ = 1 := hcent_triv _ (hNmul h₁ h1N' _ (hNinv h₂ h2N')) hfix12
      calc h₁ = (h₁ * h₂⁻¹) * h₂ := by simp [mul_assoc]
        _ = 1 * h₂ := by rw [h12]
        _ = h₂ := one_mul h₂
    have hψ_surj : N.image ψ = N :=
      Finset.eq_of_subset_of_card_le hψ_sub (by rw [Finset.card_image_of_injOn hψ_inj])
    refine ⟨hfeq2, ?_⟩
    intro m hmN
    rw [← hψ_surj] at hmN
    rcases Finset.mem_image.1 hmN with ⟨h, hhN, rfl⟩
    have hconj : t * h⁻¹ * t⁻¹ ∈ N := hNnorm t htStab h⁻¹ (hNinv h hhN)
    have hlhs : t * ψ h * t⁻¹ = (t * h * t⁻¹) * h⁻¹ := by
      dsimp [ψ]
      calc t * (h * (t * h⁻¹ * t⁻¹)) * t⁻¹
          = (t * h * t⁻¹) * ((t * t) * h⁻¹ * (t⁻¹ * t⁻¹)) := by simp [mul_assoc]
        _ = (t * h * t⁻¹) * h⁻¹ := by rw [ht2, htinv_eq, ht2]; simp
    have hrhs : (ψ h)⁻¹ = (t * h * t⁻¹) * h⁻¹ := by
      dsimp [ψ]
      rw [mul_inv_rev]
      simp [mul_assoc]
    rw [hlhs, hrhs]
  exact ⟨hpart_a, hpart_b⟩

/-! ### Part 4: Infinite Realization — PGL_2(K) Acting on Option K for Every Odd Finite Field K -/

private def mobiusFun {K : Type*} [Field K] [DecidableEq K]
    (a b c d : K) : Option K → Option K
  | none => if c = 0 then none else some (a / c)
  | some z => if c * z + d = 0 then none else some ((a * z + b) / (c * z + d))

private theorem mobiusFun_comp {K : Type*} [Field K] [DecidableEq K]
    (a₂ b₂ c₂ d₂ a₁ b₁ c₁ d₁ : K) (h₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (h₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    (x : Option K) :
    mobiusFun a₂ b₂ c₂ d₂ (mobiusFun a₁ b₁ c₁ d₁ x) =
      mobiusFun (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁) (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) x := by
  cases x with
  | none =>
    dsimp [mobiusFun]
    by_cases hc1 : c₁ = 0
    · subst hc1
      have ha1 : a₁ ≠ 0 := by intro h0; apply h₁; simp [h0]
      simp only [ite_true, mul_zero, add_zero]
      by_cases hc2 : c₂ = 0
      · subst hc2; simp
      · have hc2a1 : c₂ * a₁ ≠ 0 := mul_ne_zero hc2 ha1
        simp only [hc2, hc2a1, ite_false]
        congr 1
        rw [mul_div_mul_right a₂ c₂ ha1]
    · simp only [hc1, ite_false]
      have hden : c₂ * (a₁ / c₁) + d₂ = (c₂ * a₁ + d₂ * c₁) / c₁ := by
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ d₂ hc1]
      have hnum : a₂ * (a₁ / c₁) + b₂ = (a₂ * a₁ + b₂ * c₁) / c₁ := by
        rw [add_div, mul_div_assoc, mul_div_cancel_right₀ b₂ hc1]
      rw [hden, hnum]
      by_cases h0 : c₂ * a₁ + d₂ * c₁ = 0
      · simp [h0]
      · have h0' : (c₂ * a₁ + d₂ * c₁) / c₁ ≠ 0 := div_ne_zero h0 hc1
        simp only [h0, h0', ite_false]
        congr 1
        rw [div_div_div_cancel_right₀ hc1]
  | some z =>
    dsimp [mobiusFun]
    by_cases hcz : c₁ * z + d₁ = 0
    · simp only [hcz, ite_true]
      have hnum_ne : a₁ * z + b₁ ≠ 0 := by
        intro hnum0
        apply h₁
        have : (a₁ * d₁ - b₁ * c₁) * z = 0 := by
          have hd1 : d₁ = -(c₁ * z) := eq_neg_of_add_eq_zero_right hcz
          have hb1 : b₁ = -(a₁ * z) := eq_neg_of_add_eq_zero_right hnum0
          rw [hd1, hb1]; simp [mul_neg, mul_comm, mul_left_comm]
        by_cases hz : z = 0
        · subst hz; simp at hcz hnum0; simp [hcz, hnum0]
        · exact (mul_eq_zero.1 this).resolve_right hz
      have hden_eq : (c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁) = c₂ * (a₁ * z + b₁) := by
        calc (c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)
            = c₂ * (a₁ * z + b₁) + d₂ * (c₁ * z + d₁) := by
                simp only [add_mul, mul_add, mul_assoc, add_assoc]
                rw [add_left_comm (d₂ * (c₁ * z))]
          _ = c₂ * (a₁ * z + b₁) := by rw [hcz, mul_zero, add_zero]
      have hnum_eq : (a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁) = a₂ * (a₁ * z + b₁) := by
        calc (a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁)
            = a₂ * (a₁ * z + b₁) + b₂ * (c₁ * z + d₁) := by
                simp only [add_mul, mul_add, mul_assoc, add_assoc]
                rw [add_left_comm (b₂ * (c₁ * z))]
          _ = a₂ * (a₁ * z + b₁) := by rw [hcz, mul_zero, add_zero]
      rw [hden_eq, hnum_eq]
      by_cases hc2 : c₂ = 0
      · subst hc2; simp
      · have hne : c₂ * (a₁ * z + b₁) ≠ 0 := mul_ne_zero hc2 hnum_ne
        simp only [hc2, hne, ite_false]
        congr 1
        rw [mul_div_mul_right a₂ c₂ hnum_ne]
    · simp only [hcz, ite_false]
      have hden : c₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + d₂ =
          ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) / (c₁ * z + d₁) := by
        calc c₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + d₂
            = c₂ * (a₁ * z + b₁) / (c₁ * z + d₁) + d₂ * (c₁ * z + d₁) / (c₁ * z + d₁) := by
                rw [mul_div_assoc, mul_div_cancel_right₀ d₂ hcz]
          _ = (c₂ * (a₁ * z + b₁) + d₂ * (c₁ * z + d₁)) / (c₁ * z + d₁) := (add_div _ _ _).symm
          _ = ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) / (c₁ * z + d₁) := by
                congr 1
                simp only [add_mul, mul_add, mul_assoc, add_assoc]
                rw [add_left_comm (c₂ * b₁)]
      have hnum : a₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + b₂ =
          ((a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁)) / (c₁ * z + d₁) := by
        calc a₂ * ((a₁ * z + b₁) / (c₁ * z + d₁)) + b₂
            = a₂ * (a₁ * z + b₁) / (c₁ * z + d₁) + b₂ * (c₁ * z + d₁) / (c₁ * z + d₁) := by
                rw [mul_div_assoc, mul_div_cancel_right₀ b₂ hcz]
          _ = (a₂ * (a₁ * z + b₁) + b₂ * (c₁ * z + d₁)) / (c₁ * z + d₁) := (add_div _ _ _).symm
          _ = ((a₂ * a₁ + b₂ * c₁) * z + (a₂ * b₁ + b₂ * d₁)) / (c₁ * z + d₁) := by
                congr 1
                simp only [add_mul, mul_add, mul_assoc, add_assoc]
                rw [add_left_comm (a₂ * b₁)]
      rw [hden, hnum]
      by_cases h0 : (c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁) = 0
      · simp [h0]
      · have h0' : ((c₂ * a₁ + d₂ * c₁) * z + (c₂ * b₁ + d₂ * d₁)) / (c₁ * z + d₁) ≠ 0 :=
          div_ne_zero h0 hcz
        simp only [h0, h0', ite_false]
        congr 1
        rw [div_div_div_cancel_right₀ hcz]

private theorem mobiusFun_scalar {K : Type*} [Field K] [DecidableEq K]
    (s : K) (hs : s ≠ 0) (x : Option K) :
    mobiusFun s 0 0 s x = x := by
  cases x with
  | none => simp [mobiusFun]
  | some z =>
    simp only [mobiusFun, zero_mul, zero_add, add_zero, hs, ite_false]
    congr 1
    rw [mul_div_cancel_left₀ z hs]

private def mobiusPerm {K : Type*} [Field K] [DecidableEq K]
    (a b c d : K) (hdet : a * d - b * c ≠ 0) : Equiv.Perm (Option K) where
  toFun := mobiusFun a b c d
  invFun := mobiusFun d (-b) (-c) a
  left_inv := by
    intro x
    have hdet' : d * a - (-b) * (-c) ≠ 0 := by
      rw [mul_comm d a, neg_mul_neg]; exact hdet
    rw [mobiusFun_comp d (-b) (-c) a a b c d hdet hdet' x]
    have h1 : d * a + -b * c = a * d - b * c := by rw [mul_comm d a, neg_mul, sub_eq_add_neg]
    have h2 : d * b + -b * d = 0 := by rw [mul_comm d b, neg_mul, add_neg_cancel]
    have h3 : -c * a + a * c = 0 := by rw [neg_mul, mul_comm c a, neg_add_cancel]
    have h4 : -c * b + a * d = a * d - b * c := by
      rw [neg_mul, mul_comm c b, add_comm, sub_eq_add_neg]
    rw [h1, h2, h3, h4]
    exact mobiusFun_scalar (a * d - b * c) hdet x
  right_inv := by
    intro x
    have hdet' : d * a - (-b) * (-c) ≠ 0 := by
      rw [mul_comm d a, neg_mul_neg]; exact hdet
    rw [mobiusFun_comp a b c d d (-b) (-c) a hdet' hdet x]
    have h1 : a * d + b * -c = a * d - b * c := by rw [mul_neg, sub_eq_add_neg]
    have h2 : a * -b + b * a = 0 := by rw [mul_neg, mul_comm b a, neg_add_cancel]
    have h3 : c * d + d * -c = 0 := by rw [mul_neg, mul_comm d c, add_neg_cancel]
    have h4 : c * -b + d * a = a * d - b * c := by
      rw [mul_neg, mul_comm c b, mul_comm d a, add_comm, sub_eq_add_neg]
    rw [h1, h2, h3, h4]
    exact mobiusFun_scalar (a * d - b * c) hdet x

private theorem cancel_outer {K : Type*} [Field K] (A B C D E F : K) :
    (A + B + (C + D)) - (A + E + (F + D)) = (B + C) - (E + F) := by
  have h1 : A + B + (C + D) = (A + D) + (B + C) := by
    simp only [add_assoc]; rw [add_comm C D, add_left_comm B D]
  have h2 : A + E + (F + D) = (A + D) + (E + F) := by
    simp only [add_assoc]; rw [add_comm F D, add_left_comm E D]
  rw [h1, h2, add_sub_add_left_eq_sub]

private theorem det_mul_ne_zero {K : Type*} [Field K]
    {a₂ b₂ c₂ d₂ a₁ b₁ c₁ d₁ : K}
    (h₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (h₂ : a₂ * d₂ - b₂ * c₂ ≠ 0) :
    (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) - (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) ≠ 0 := by
  have heq : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) -
      (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) =
      (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) := by
    have t1 : (a₂ * a₁ + b₂ * c₁) * (c₂ * b₁ + d₂ * d₁) =
        a₂ * c₂ * (a₁ * b₁) + a₂ * d₂ * (a₁ * d₁) + (b₂ * c₂ * (b₁ * c₁) + b₂ * d₂ * (c₁ * d₁)) := by
      rw [add_mul, mul_add, mul_add]
      congr 1
      · congr 1 <;> simp only [mul_left_comm, mul_comm]
      · congr 1 <;> simp only [mul_left_comm, mul_comm]
    have t2 : (a₂ * b₁ + b₂ * d₁) * (c₂ * a₁ + d₂ * c₁) =
        a₂ * c₂ * (a₁ * b₁) + a₂ * d₂ * (b₁ * c₁) + (b₂ * c₂ * (a₁ * d₁) + b₂ * d₂ * (c₁ * d₁)) := by
      rw [add_mul, mul_add, mul_add]
      congr 1
      · congr 1 <;> simp only [mul_left_comm, mul_comm]
      · congr 1 <;> simp only [mul_left_comm, mul_comm]
    have t3 : (a₂ * d₂ - b₂ * c₂) * (a₁ * d₁ - b₁ * c₁) =
        (a₂ * d₂ * (a₁ * d₁) + b₂ * c₂ * (b₁ * c₁)) -
        (a₂ * d₂ * (b₁ * c₁) + b₂ * c₂ * (a₁ * d₁)) := by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, neg_sub, sub_eq_add_neg, sub_eq_add_neg,
        sub_eq_add_neg, neg_add]
      simp only [add_assoc, add_left_comm]
    rw [t1, t2, t3]
    exact cancel_outer _ _ _ _ _ _
  rw [heq]
  exact mul_ne_zero h₂ h₁

private theorem part4_pgl2_realization (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hodd : Fintype.card K % 2 = 1) :
    ∃ (G : FinPermGroup (Option K)) (N : Finset (Equiv.Perm (Option K))),
      Fintype.card (Option K) = Fintype.card K + 1 ∧
      N.card = Fintype.card K ∧
      IsDoublyTransitive G ∧
      IsAbelianNormalInStab G none N ∧
      ActsRegularlyOff N none ∧
      ∃ t ∈ pointStab G none, t ≠ 1 ∧ t * t = 1 ∧ (fixSet t).card = 2 := by
  let carrier : Finset (Equiv.Perm (Option K)) :=
    (Finset.univ : Finset K).biUnion fun a =>
    (Finset.univ : Finset K).biUnion fun b =>
    (Finset.univ : Finset K).biUnion fun c =>
    (Finset.univ : Finset K).biUnion fun d =>
      if h : a * d - b * c ≠ 0 then {mobiusPerm a b c d h} else ∅
  have hmem_mob : ∀ (a b c d : K) (hdet : a * d - b * c ≠ 0),
      mobiusPerm a b c d hdet ∈ carrier := by
    intro a b c d hdet
    simp only [carrier, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨a, b, c, d, ?_⟩
    rw [dif_pos hdet]
    exact Finset.mem_singleton_self _
  have hmem_iff : ∀ g ∈ carrier, ∃ (a b c d : K) (hdet : a * d - b * c ≠ 0),
      g = mobiusPerm a b c d hdet := by
    intro g hg
    simp only [carrier, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨a, b, c, d, hg'⟩
    by_cases hdet : a * d - b * c ≠ 0
    · rw [dif_pos hdet, Finset.mem_singleton] at hg'
      exact ⟨a, b, c, d, hdet, hg'⟩
    · rw [dif_neg hdet] at hg'
      exact absurd hg' (Finset.notMem_empty _)
  have h1_eq : (1 : Equiv.Perm (Option K)) = mobiusPerm 1 0 0 1 (by simp) := by
    apply Equiv.ext; intro x; exact (mobiusFun_scalar (1 : K) one_ne_zero x).symm
  let G : FinPermGroup (Option K) :=
    { carrier := carrier
      one_mem := h1_eq ▸ hmem_mob 1 0 0 1 (by simp)
      mul_mem := by
        intro g₁ g₂ hg₁ hg₂
        rcases hmem_iff g₁ hg₁ with ⟨a₂, b₂, c₂, d₂, h₂, rfl⟩
        rcases hmem_iff g₂ hg₂ with ⟨a₁, b₁, c₁, d₁, h₁, rfl⟩
        have hdet := det_mul_ne_zero h₁ h₂
        have hmul : mobiusPerm a₂ b₂ c₂ d₂ h₂ * mobiusPerm a₁ b₁ c₁ d₁ h₁ =
            mobiusPerm (a₂ * a₁ + b₂ * c₁) (a₂ * b₁ + b₂ * d₁)
              (c₂ * a₁ + d₂ * c₁) (c₂ * b₁ + d₂ * d₁) hdet := by
          apply Equiv.ext; intro x
          exact mobiusFun_comp a₂ b₂ c₂ d₂ a₁ b₁ c₁ d₁ h₁ h₂ x
        rw [hmul]
        exact hmem_mob _ _ _ _ hdet
      inv_mem := by
        intro g hg
        rcases hmem_iff g hg with ⟨a, b, c, d, hdet, rfl⟩
        have hdet' : d * a - (-b) * (-c) ≠ 0 := by
          rw [mul_comm d a, neg_mul_neg]; exact hdet
        have hinv : (mobiusPerm a b c d hdet)⁻¹ = mobiusPerm d (-b) (-c) a hdet' := by
          apply Equiv.ext; intro x; rfl
        rw [hinv]
        exact hmem_mob _ _ _ _ hdet' }
  let trans : K → Equiv.Perm (Option K) := fun b => mobiusPerm 1 b 0 1 (by simp)
  have htrans_none : ∀ b : K, trans b none = none := fun b => by simp [trans, mobiusPerm, mobiusFun]
  have htrans_some : ∀ b z : K, trans b (some z) = some (z + b) := fun b z => by
    simp [trans, mobiusPerm, mobiusFun]
  have htrans_inj : Function.Injective trans := by
    intro b₁ b₂ heq
    have h0 := congrArg (fun g : Equiv.Perm (Option K) => g (some 0)) heq
    simp only [htrans_some, zero_add, Option.some.injEq] at h0
    exact h0
  let N : Finset (Equiv.Perm (Option K)) := Finset.univ.image trans
  have hNcard : N.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ htrans_inj, Finset.card_univ]
  have h2t : IsDoublyTransitive G := by
    have hfrom0 : ∀ y₁ y₂ : Option K, y₁ ≠ y₂ →
        ∃ g ∈ G.carrier, g none = y₁ ∧ g (some 0) = y₂ := by
      intro y₁ y₂ hne
      cases y₁ with
      | none =>
        cases y₂ with
        | none => exact absurd rfl hne
        | some w =>
          refine ⟨trans w, hmem_mob 1 w 0 1 (by simp), htrans_none w, ?_⟩
          rw [htrans_some, zero_add]
      | some u =>
        cases y₂ with
        | none =>
          have hdet : u * 0 - 1 * 1 ≠ 0 := by simp
          refine ⟨mobiusPerm u 1 1 0 hdet, hmem_mob u 1 1 0 hdet, ?_, ?_⟩
          · simp [mobiusPerm, mobiusFun]
          · simp [mobiusPerm, mobiusFun]
        | some w =>
          have huw : u - w ≠ 0 := sub_ne_zero.2 (fun h => hne (congrArg some h))
          have hdet : u * 1 - w * 1 ≠ 0 := by simpa using huw
          refine ⟨mobiusPerm u w 1 1 hdet, hmem_mob u w 1 1 hdet, ?_, ?_⟩
          · simp [mobiusPerm, mobiusFun]
          · simp [mobiusPerm, mobiusFun]
    intro x₁ x₂ y₁ y₂ hx hy
    rcases hfrom0 x₁ x₂ hx with ⟨g₁, hg₁, h1a, h1b⟩
    rcases hfrom0 y₁ y₂ hy with ⟨g₂, hg₂, h2a, h2b⟩
    refine ⟨g₂ * g₁⁻¹, G.mul_mem _ _ hg₂ (G.inv_mem _ hg₁), ?_, ?_⟩
    · change g₂ (g₁⁻¹ x₁) = y₁
      rw [← h1a, perm_inv_apply, h2a]
    · change g₂ (g₁⁻¹ x₂) = y₂
      rw [← h1b, perm_inv_apply, h2b]
  have hNabNorm : IsAbelianNormalInStab G none N := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.mem_image.2 ⟨0, Finset.mem_univ _, ?_⟩
      apply Equiv.ext; intro x
      cases x with
      | none => exact htrans_none 0
      | some z => rw [htrans_some, add_zero]; rfl
    · intro h hhN
      rcases Finset.mem_image.1 hhN with ⟨b, _, rfl⟩
      exact Finset.mem_filter.2 ⟨hmem_mob 1 b 0 1 (by simp), htrans_none b⟩
    · intro h₁ hh₁ h₂ hh₂
      rcases Finset.mem_image.1 hh₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.1 hh₂ with ⟨b₂, _, rfl⟩
      refine Finset.mem_image.2 ⟨b₁ + b₂, Finset.mem_univ _, ?_⟩
      apply Equiv.ext; intro x
      cases x with
      | none => simp [htrans_none]
      | some z =>
        change trans (b₁ + b₂) (some z) = trans b₁ (trans b₂ (some z))
        rw [htrans_some, htrans_some, htrans_some, add_assoc, add_comm b₂ b₁]
    · intro h hh
      rcases Finset.mem_image.1 hh with ⟨b, _, rfl⟩
      refine Finset.mem_image.2 ⟨-b, Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro x
      cases x with
      | none =>
        rw [htrans_none]
        exact (Equiv.symm_apply_eq (trans b)).2 (htrans_none b).symm |>.symm
      | some z =>
        rw [htrans_some]
        exact ((Equiv.symm_apply_eq (trans b)).2 (by rw [htrans_some, ← sub_eq_add_neg, sub_add_cancel])).symm
    · intro h₁ hh₁ h₂ hh₂
      rcases Finset.mem_image.1 hh₁ with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.1 hh₂ with ⟨b₂, _, rfl⟩
      apply Equiv.ext; intro x
      cases x with
      | none => simp [htrans_none]
      | some z =>
        change trans b₁ (trans b₂ (some z)) = trans b₂ (trans b₁ (some z))
        rw [htrans_some, htrans_some, htrans_some, htrans_some, add_assoc, add_assoc, add_comm b₂ b₁]
    · intro g hgStab h hhN
      rcases Finset.mem_image.1 hhN with ⟨u, _, rfl⟩
      have hgG : g ∈ G.carrier := (Finset.mem_filter.1 hgStab).1
      have hgnone : g none = none := (Finset.mem_filter.1 hgStab).2
      rcases hmem_iff g hgG with ⟨a, b, c, d, hdet, rfl⟩
      have hc0 : c = 0 := by
        by_contra hc
        dsimp [mobiusPerm, mobiusFun] at hgnone
        simp [hc] at hgnone
      subst hc0
      have ha : a ≠ 0 := by intro h0; apply hdet; simp [h0]
      have hd : d ≠ 0 := by intro h0; apply hdet; simp [h0]
      refine Finset.mem_image.2 ⟨a * u / d, Finset.mem_univ _, ?_⟩
      apply Equiv.ext; intro x
      cases x with
      | none =>
        have hg_inv_none : (mobiusPerm a b 0 d hdet)⁻¹ none = none :=
          (Equiv.symm_apply_eq _).2 (by simp [mobiusPerm, mobiusFun])
        change trans (a * u / d) none = mobiusPerm a b 0 d hdet (trans u ((mobiusPerm a b 0 d hdet)⁻¹ none))
        rw [htrans_none, hg_inv_none, htrans_none]
        simp [mobiusPerm, mobiusFun]
      | some z =>
        change trans (a * u / d) (some z) =
          mobiusPerm a b 0 d hdet (trans u ((mobiusPerm a b 0 d hdet)⁻¹ (some z)))
        have hg_inv_some : (mobiusPerm a b 0 d hdet)⁻¹ (some z) = some ((d * z - b) / a) := by
          dsimp [mobiusPerm, mobiusFun]
          simp only [neg_zero, zero_mul, zero_add, ha, ite_false]
          congr 1; rw [sub_eq_add_neg]
        rw [htrans_some, hg_inv_some, htrans_some]
        dsimp [mobiusPerm, mobiusFun]
        simp only [zero_mul, zero_add, hd, ite_false]
        congr 1
        rw [mul_add, mul_div_cancel₀ _ ha, add_right_comm (d * z - b) (a * u) b, sub_add_cancel, add_div, mul_div_cancel_left₀ z hd]
  have hreg : ActsRegularlyOff N none := by
    constructor
    · intro h hhN y hy hfix
      rcases Finset.mem_image.1 hhN with ⟨b, _, rfl⟩
      cases y with
      | none => exact absurd rfl hy
      | some z =>
        rw [htrans_some] at hfix
        have hb0 : b = 0 := by
          have hz : z + b = z := Option.some.inj hfix
          exact add_left_cancel (hz.trans (add_zero z).symm)
        subst hb0
        apply Equiv.ext; intro x
        cases x with
        | none => exact htrans_none 0
        | some w => rw [htrans_some, add_zero]; rfl
    · intro y z hy hz
      cases y with
      | none => exact absurd rfl hy
      | some u =>
        cases z with
        | none => exact absurd rfl hz
        | some v =>
          refine ⟨trans (v - u), Finset.mem_image.2 ⟨v - u, Finset.mem_univ _, rfl⟩, ?_⟩
          rw [htrans_some, add_sub_cancel]
  -- Construct involution t(z) = -z fixing exactly {none, some 0}
  have htwo_ne : (2 : K) ≠ 0 := by
    intro h2
    have h2dvd : 2 ∣ Fintype.card K := by
      rw [← Finset.card_univ]
      refine two_dvd_of_fpf_involution (fun z : K => z + 1) (Finset.univ : Finset K).card
        Finset.univ rfl (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro z _
        rw [add_assoc, one_add_one_eq_two, h2, add_zero]
      · intro z _ heq
        exact one_ne_zero (add_left_cancel (heq.trans (add_zero z).symm))
    rcases h2dvd with ⟨q, hq⟩
    omega
  have hneg1_ne : (-1 : K) ≠ 1 := by
    intro h
    apply htwo_ne
    calc (2 : K) = 1 + 1 := (one_add_one_eq_two).symm
      _ = -1 + 1 := congrArg (· + (1 : K)) h.symm
      _ = 0 := neg_add_cancel 1
  have htdet : (-1 : K) * 1 - 0 * 0 ≠ 0 := by simp
  let t : Equiv.Perm (Option K) := mobiusPerm (-1) 0 0 1 htdet
  have ht_none : t none = none := by simp [t, mobiusPerm, mobiusFun]
  have ht_some : ∀ z : K, t (some z) = some (-z) := fun z => by
    simp [t, mobiusPerm, mobiusFun]
  have htStab : t ∈ pointStab G none :=
    Finset.mem_filter.2 ⟨hmem_mob (-1) 0 0 1 htdet, ht_none⟩
  have ht_ne : t ≠ 1 := by
    intro h
    have h1 := congrArg (fun g : Equiv.Perm (Option K) => g (some 1)) h
    simp only [ht_some, Equiv.Perm.one_apply, Option.some.injEq] at h1
    exact hneg1_ne h1
  have ht2 : t * t = 1 := by
    apply Equiv.ext; intro x
    cases x with
    | none => change t (t none) = none; rw [ht_none, ht_none]
    | some z => change t (t (some z)) = some z; rw [ht_some, ht_some, neg_neg]
  have hfix_t : (fixSet t).card = 2 := by
    have hset : fixSet t = {none, some 0} := by
      ext x
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases x with
      | none => simp [ht_none]
      | some z =>
        simp only [ht_some, Option.some.injEq, reduceCtorEq, false_or]
        constructor
        · intro hz
          have h2z : (2 : K) * z = 0 := by
            calc (2 : K) * z = (1 + 1) * z := by rw [one_add_one_eq_two]
              _ = z + z := by rw [add_mul, one_mul]
              _ = -z + z := by rw [hz]
              _ = 0 := neg_add_cancel z
          exact (mul_eq_zero.1 h2z).resolve_left htwo_ne
        · rintro rfl; exact neg_zero
    rw [hset, Finset.card_pair (by simp)]
  exact ⟨G, N, Fintype.card_option, hNcard, h2t, hNabNorm, hreg, t, htStab, ht_ne, ht2, hfix_t⟩

private theorem main_proved : type_of% @OMA.S_mo_470826.main :=
  ⟨fun _ _ _ G x N hcard h2t hN hsemi =>
      ⟨part1_div_ti_count G x N hcard h2t hN hsemi,
       fun hreg => part2_regular G x N hcard hN hreg,
       fun heven => part3_involutions G x N hcard h2t hN hsemi heven⟩,
   part4_pgl2_realization⟩

end OMA.P_mo_470826

theorem OMA.solution : type_of% @OMA.S_mo_470826.main := OMA.P_mo_470826.main_proved
