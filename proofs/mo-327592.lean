import OMAStatements.S_mo_327592

namespace MO327592Proof

open OMA.S_mo_327592

/-! ### Section 1: Exact Associated-Prime Criterion and Finite Witness Search (Part 1) -/

private lemma mem_primeTorsion {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    {P : Ideal R} {v : W} :
    v ∈ primeTorsion P ↔ ∀ r ∈ P, r • v = 0 :=
  Iff.rfl

private lemma lift_lt_iff {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    {X' : Submodule R W} {w : W} :
    X' < X' ⊔ Submodule.span R {w} ↔ X'.mkQ w ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ h0
    have hw : w ∈ X' := (Submodule.Quotient.mk_eq_zero X').mp h0
    apply hne
    exact (sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))).symm
  · intro h0
    refine ⟨le_sup_left, fun heq => h0 ?_⟩
    have hle : Submodule.span R {w} ≤ X' := by
      rw [heq]; exact le_sup_right
    exact (Submodule.Quotient.mk_eq_zero X').mpr (hle (Submodule.subset_span rfl))

private lemma lift_disjoint_iff {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    {X' Y : Submodule R W} (hXY : X' ⊓ Y = ⊥) {w : W} :
    (X' ⊔ Submodule.span R {w}) ⊓ Y = ⊥ ↔
      Submodule.span R {X'.mkQ w} ⊓ Y.map X'.mkQ = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [Submodule.mem_span_singleton] at hv1
    rcases hv1 with ⟨r, rfl⟩
    rw [Submodule.mem_map] at hv2
    rcases hv2 with ⟨y, hyY, hyq⟩
    have hdiff : y - r • w ∈ X' := by
      rw [← Submodule.Quotient.mk_eq_zero X']
      change X'.mkQ (y - r • w) = 0
      rw [map_sub, map_smul]
      exact sub_eq_zero.mpr hyq
    have hy_sup : y ∈ X' ⊔ Submodule.span R {w} := by
      have : y = (y - r • w) + r • w := by abel
      rw [this]
      exact Submodule.add_mem_sup hdiff (Submodule.smul_mem _ r (Submodule.subset_span rfl))
    have hy0 : y = 0 := by
      have : y ∈ (X' ⊔ Submodule.span R {w}) ⊓ Y := ⟨hy_sup, hyY⟩
      rwa [h, Submodule.mem_bot] at this
    rw [← hyq, hy0, map_zero]
    exact Submodule.zero_mem _
  · intro h
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf] at hy
    rcases hy with ⟨hy1, hyY⟩
    rw [Submodule.mem_sup] at hy1
    rcases hy1 with ⟨x, hxX, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨r, rfl⟩
    have hmk : X'.mkQ (x + r • w) = r • X'.mkQ w := by
      have hx0 : X'.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero X').mpr hxX
      rw [map_add, map_smul, hx0, zero_add]
    have hmem : r • X'.mkQ w ∈ Submodule.span R {X'.mkQ w} ⊓ Y.map X'.mkQ := by
      refine ⟨Submodule.smul_mem _ r (Submodule.subset_span rfl), ?_⟩
      exact ⟨x + r • w, hyY, hmk⟩
    rw [h, Submodule.mem_bot] at hmem
    have hzero : X'.mkQ (x + r • w) = 0 := by rwa [hmk]
    have hinX : x + r • w ∈ X' := (Submodule.Quotient.mk_eq_zero X').mp hzero
    have hinBot : x + r • w ∈ X' ⊓ Y := ⟨hinX, hyY⟩
    rwa [hXY] at hinBot

private lemma exists_gen_colon_le {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {P : Ideal R} (hP : P.IsPrime) {N : Submodule R V}
    {S : Finset V} (hS : Submodule.span R (S : Set V) = primeTorsion P)
    (hcol : N.colon (primeTorsion (V := V) P : Set V) ≤ P) :
    ∃ a ∈ S, N.colon {a} ≤ P := by
  by_contra hall
  push Not at hall
  have hex : ∀ a ∈ S, ∃ s : R, s ∈ N.colon {a} ∧ s ∉ P := by
    intro a ha
    have hnot := hall a ha
    rw [SetLike.not_le_iff_exists] at hnot
    exact hnot
  choose f hf using hex
  let s : R := ∏ a ∈ S.attach, f a.1 a.2
  have hsP : s ∉ P := by
    intro hs
    rw [hP.prod_mem_iff] at hs
    rcases hs with ⟨a, _, hfa⟩
    exact (hf a.1 a.2).2 hfa
  have hs_col : s ∈ N.colon (primeTorsion (V := V) P : Set V) := by
    rw [Submodule.mem_colon]
    intro v hv
    have hv' : v ∈ Submodule.span R (S : Set V) := by rwa [hS]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
    · intro a ha
      have hmem_attach : (⟨a, ha⟩ : {x // x ∈ S}) ∈ S.attach := Finset.mem_attach S ⟨a, ha⟩
      have hdvd : f a ha ∣ s := Finset.dvd_prod_of_mem (fun b => f b.1 b.2) hmem_attach
      rcases hdvd with ⟨t, ht⟩
      rw [ht, mul_comm, mul_smul]
      exact N.smul_mem t (Submodule.mem_colon_singleton.mp (hf a ha).1)
    · rw [smul_zero]; exact N.zero_mem
    · intro x y _ _ hx hy
      rw [smul_add]; exact N.add_mem hx hy
    · intro c x _ hx
      rw [smul_comm]; exact N.smul_mem c hx
  exact hsP (hcol hs_col)

private lemma witness_from_pair {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {P : Ideal R} (hP : P.IsPrime) {Y₀ Z₀ : Submodule R V} {a b : V}
    (haP : a ∈ primeTorsion P) (hbP : b ∈ primeTorsion P)
    (haY : Y₀.colon {a} ≤ P) (hbZ : Z₀.colon {b} ≤ P) :
    ∃ v : V, (v = a ∨ v = b ∨ v = a + b) ∧
      v ∈ primeTorsion P ∧ Y₀.colon {v} ≤ P ∧ Z₀.colon {v} ≤ P := by
  by_cases haZ : Z₀.colon {a} ≤ P
  · exact ⟨a, Or.inl rfl, haP, haY, haZ⟩
  · by_cases hbY : Y₀.colon {b} ≤ P
    · exact ⟨b, Or.inr (Or.inl rfl), hbP, hbY, hbZ⟩
    · refine ⟨a + b, Or.inr (Or.inr rfl), (primeTorsion P).add_mem haP hbP, ?_, ?_⟩
      · rw [SetLike.not_le_iff_exists] at hbY
        rcases hbY with ⟨sY, hsY_col, hsY_notP⟩
        have hsYb : sY • b ∈ Y₀ := Submodule.mem_colon_singleton.mp hsY_col
        intro r hr
        have hrab : r • (a + b) ∈ Y₀ := Submodule.mem_colon_singleton.mp hr
        have h1 : sY • (r • (a + b)) ∈ Y₀ := Y₀.smul_mem sY hrab
        have h2 : (sY * r) • a + r • (sY • b) ∈ Y₀ := by
          have heq : sY • (r • (a + b)) = (sY * r) • a + r • (sY • b) := by
            rw [smul_add, smul_add, ← mul_smul sY r a, ← mul_smul sY r b, ← mul_smul r sY b,
              mul_comm r sY]
          rwa [heq] at h1
        have h3 : (sY * r) • a ∈ Y₀ := by
          have := Y₀.sub_mem h2 (Y₀.smul_mem r hsYb)
          simpa using this
        have hmulP : sY * r ∈ P := haY (Submodule.mem_colon_singleton.mpr h3)
        exact (hP.mem_or_mem hmulP).resolve_left hsY_notP
      · rw [SetLike.not_le_iff_exists] at haZ
        rcases haZ with ⟨sZ, hsZ_col, hsZ_notP⟩
        have hsZa : sZ • a ∈ Z₀ := Submodule.mem_colon_singleton.mp hsZ_col
        intro r hr
        have hrab : r • (a + b) ∈ Z₀ := Submodule.mem_colon_singleton.mp hr
        have h1 : sZ • (r • (a + b)) ∈ Z₀ := Z₀.smul_mem sZ hrab
        have h2 : r • (sZ • a) + (sZ * r) • b ∈ Z₀ := by
          have heq : sZ • (r • (a + b)) = r • (sZ • a) + (sZ * r) • b := by
            rw [smul_add, smul_add, ← mul_smul sZ r a, ← mul_smul sZ r b, ← mul_smul r sZ a,
              mul_comm r sZ]
          rwa [heq] at h1
        have h3 : (sZ * r) • b ∈ Z₀ := by
          have := Z₀.sub_mem h2 (Z₀.smul_mem r hsZa)
          simpa using this
        have hmulP : sZ * r ∈ P := hbZ (Submodule.mem_colon_singleton.mpr h3)
        exact (hP.mem_or_mem hmulP).resolve_left hsZ_notP

private lemma witness_properties {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {P : Ideal R} (hP : P.IsPrime) {Y₀ Z₀ : Submodule R V} {v : V}
    (hvP : v ∈ primeTorsion P) (hvY : Y₀.colon {v} ≤ P) (hvZ : Z₀.colon {v} ≤ P) :
    v ≠ 0 ∧ Submodule.span R {v} ⊓ Y₀ = ⊥ ∧ Submodule.span R {v} ⊓ Z₀ = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv0
    have h1 : (1 : R) ∈ Y₀.colon {v} := by
      rw [Submodule.mem_colon_singleton, hv0, smul_zero]; exact Y₀.zero_mem
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (hvY h1))
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [Submodule.mem_span_singleton] at hx1
    rcases hx1 with ⟨r, rfl⟩
    have hr : r ∈ P := hvY (Submodule.mem_colon_singleton.mpr hx2)
    rw [hvP r hr]; exact Submodule.zero_mem _
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rcases hx with ⟨hx1, hx2⟩
    rw [Submodule.mem_span_singleton] at hx1
    rcases hx1 with ⟨r, rfl⟩
    have hr : r ∈ P := hvZ (Submodule.mem_colon_singleton.mpr hx2)
    rw [hvP r hr]; exact Submodule.zero_mem _

private lemma exists_assPrime_in_cyclic {R V : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V] {v : V} (hv : v ≠ 0) :
    ∃ (P : Ideal R) (u : V), P ∈ associatedPrimes R V ∧
      u ∈ Submodule.span R {v} ∧ u ≠ 0 ∧ (⊥ : Submodule R V).colon {u} = P := by
  let S : Set (Ideal R) :=
    {I : Ideal R | ∃ u ∈ Submodule.span R {v}, u ≠ 0 ∧ (⊥ : Submodule R V).colon {u} = I}
  have hS_ne : S.Nonempty := ⟨(⊥ : Submodule R V).colon {v}, v, Submodule.subset_span rfl, hv, rfl⟩
  have hwf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := wellFounded_gt
  obtain ⟨P, hPS, hPmax⟩ := hwf.has_min S hS_ne
  rcases hPS with ⟨u, hu_span, hu_ne, hu_eq⟩
  have hP_prime : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ P := by rw [htop]; trivial
      rw [← hu_eq, Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot] at h1
      exact hu_ne h1
    · intro a b hab
      by_cases hb : b ∈ P
      · exact Or.inr hb
      · left
        have hbu_ne : b • u ≠ 0 := by
          intro h0
          apply hb
          rw [← hu_eq, Submodule.mem_colon_singleton, Submodule.mem_bot]
          exact h0
        have hbu_span : b • u ∈ Submodule.span R {v} := Submodule.smul_mem _ b hu_span
        have hle : P ≤ (⊥ : Submodule R V).colon {b • u} := by
          intro r hr
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_comm]
          have hru : r • u = 0 := by
            rw [← hu_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr; exact hr
          rw [hru, smul_zero]
        have heq : (⊥ : Submodule R V).colon {b • u} = P := by
          by_contra hne
          have hlt : P < (⊥ : Submodule R V).colon {b • u} := lt_of_le_of_ne hle (Ne.symm hne)
          exact hPmax _ ⟨b • u, hbu_span, hbu_ne, rfl⟩ hlt
        rw [← heq, Submodule.mem_colon_singleton, Submodule.mem_bot, ← mul_smul]
        rw [← hu_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at hab
        exact hab
  have hPass : P ∈ associatedPrimes R V := by
    refine ⟨hP_prime, u, ?_⟩
    rw [hu_eq, hP_prime.radical]
  exact ⟨P, u, hPass, hu_span, hu_ne, hu_eq⟩

private lemma part1_theorem {R W : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup W] [Module R W] [Module.Finite R W]
    (X' Y Z : Submodule R W) (hXY : X' ⊓ Y = ⊥) (hXZ : X' ⊓ Z = ⊥) :
    let V := W ⧸ X'
    let Y₀ := Y.map X'.mkQ
    let Z₀ := Z.map X'.mkQ
    (¬ IsMaximalDisjoint X' Y Z ↔
      ∃ P ∈ associatedPrimes R V,
        Y₀.colon (primeTorsion (V := V) P : Set V) ≤ P ∧
        Z₀.colon (primeTorsion (V := V) P : Set V) ≤ P) ∧
    (∀ P ∈ associatedPrimes R V,
      Y₀.colon (primeTorsion (V := V) P : Set V) ≤ P →
      Z₀.colon (primeTorsion (V := V) P : Set V) ≤ P →
      ∀ S : Finset V, Submodule.span R (S : Set V) = primeTorsion P →
        ∃ v : V, (v ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, v = a + b) ∧
          ∀ w : W, X'.mkQ w = v →
            X' < X' ⊔ Submodule.span R {w} ∧
            (X' ⊔ Submodule.span R {w}) ⊓ Y = ⊥ ∧
            (X' ⊔ Submodule.span R {w}) ⊓ Z = ⊥) := by
  intro V Y₀ Z₀
  have hpart2 : ∀ P ∈ associatedPrimes R V,
      Y₀.colon (primeTorsion (V := V) P : Set V) ≤ P →
      Z₀.colon (primeTorsion (V := V) P : Set V) ≤ P →
      ∀ S : Finset V, Submodule.span R (S : Set V) = primeTorsion P →
        ∃ v : V, (v ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, v = a + b) ∧
          ∀ w : W, X'.mkQ w = v →
            X' < X' ⊔ Submodule.span R {w} ∧
            (X' ⊔ Submodule.span R {w}) ⊓ Y = ⊥ ∧
            (X' ⊔ Submodule.span R {w}) ⊓ Z = ⊥ := by
    intro P hP hYcol hZcol S hS
    have hP_prime : P.IsPrime := hP.toIsPrime
    obtain ⟨a, haS, haY⟩ := exists_gen_colon_le hP_prime hS hYcol
    obtain ⟨b, hbS, hbZ⟩ := exists_gen_colon_le hP_prime hS hZcol
    have haP : a ∈ primeTorsion P := by rw [← hS]; exact Submodule.subset_span haS
    have hbP : b ∈ primeTorsion P := by rw [← hS]; exact Submodule.subset_span hbS
    obtain ⟨v, hv_form, hvP, hvY, hvZ⟩ := witness_from_pair hP_prime haP hbP haY hbZ
    obtain ⟨hv_ne, hv_disjY, hv_disjZ⟩ := witness_properties hP_prime hvP hvY hvZ
    refine ⟨v, ?_, ?_⟩
    · rcases hv_form with rfl | rfl | rfl
      · exact Or.inl haS
      · exact Or.inl hbS
      · exact Or.inr ⟨a, haS, b, hbS, rfl⟩
    · intro w hw
      refine ⟨lift_lt_iff.mpr (hw.symm ▸ hv_ne), ?_, ?_⟩
      · exact (lift_disjoint_iff hXY).mpr (hw.symm ▸ hv_disjY)
      · exact (lift_disjoint_iff hXZ).mpr (hw.symm ▸ hv_disjZ)
  refine ⟨?_, hpart2⟩
  constructor
  · intro hnotmax
    have hex : ∃ X'' : Submodule R W, X' ≤ X'' ∧ X'' ⊓ Y = ⊥ ∧ X'' ⊓ Z = ⊥ ∧ X'' ≠ X' := by
      by_contra h
      push Not at h
      exact hnotmax ⟨hXY, hXZ, h⟩
    rcases hex with ⟨X'', hle, hX''Y, hX''Z, hne⟩
    have hlt : X' < X'' := lt_of_le_of_ne hle (Ne.symm hne)
    obtain ⟨w, hwX'', hwNotX'⟩ := SetLike.exists_of_lt hlt
    have hsup_le : X' ⊔ Submodule.span R {w} ≤ X'' :=
      sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwX''))
    have hsupY : (X' ⊔ Submodule.span R {w}) ⊓ Y = ⊥ :=
      eq_bot_iff.mpr (le_trans (inf_le_inf_right Y hsup_le) (le_of_eq hX''Y))
    have hsupZ : (X' ⊔ Submodule.span R {w}) ⊓ Z = ⊥ :=
      eq_bot_iff.mpr (le_trans (inf_le_inf_right Z hsup_le) (le_of_eq hX''Z))
    have hv_ne : X'.mkQ w ≠ 0 := by
      intro h0; exact hwNotX' ((Submodule.Quotient.mk_eq_zero X').mp h0)
    have hvY : Submodule.span R {X'.mkQ w} ⊓ Y₀ = ⊥ := (lift_disjoint_iff hXY).mp hsupY
    have hvZ : Submodule.span R {X'.mkQ w} ⊓ Z₀ = ⊥ := (lift_disjoint_iff hXZ).mp hsupZ
    obtain ⟨P, u, hPass, hu_span, hu_ne, hu_eq⟩ := exists_assPrime_in_cyclic (R := R) hv_ne
    have huP : u ∈ primeTorsion P := by
      intro r hr
      rw [← hu_eq, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
      exact hr
    refine ⟨P, hPass, ?_, ?_⟩
    · intro r hr
      have hruY : r • u ∈ Y₀ := Submodule.mem_colon.mp hr u huP
      have hru0 : r • u = 0 := by
        have : r • u ∈ Submodule.span R {X'.mkQ w} ⊓ Y₀ :=
          ⟨Submodule.smul_mem _ r hu_span, hruY⟩
        rwa [hvY, Submodule.mem_bot] at this
      rw [← hu_eq, Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact hru0
    · intro r hr
      have hruZ : r • u ∈ Z₀ := Submodule.mem_colon.mp hr u huP
      have hru0 : r • u = 0 := by
        have : r • u ∈ Submodule.span R {X'.mkQ w} ⊓ Z₀ :=
          ⟨Submodule.smul_mem _ r hu_span, hruZ⟩
        rwa [hvZ, Submodule.mem_bot] at this
      rw [← hu_eq, Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact hru0
  · rintro ⟨P, hPass, hYcol, hZcol⟩ hmax
    have : IsNoetherian R V := isNoetherian_of_isNoetherianRing_of_finite R V
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian (primeTorsion (V := V) P)
    obtain ⟨v, _, hv_lift⟩ := hpart2 P hPass hYcol hZcol S hS
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective X' v
    obtain ⟨hlt, hdisjY, hdisjZ⟩ := hv_lift w rfl
    have heq := hmax.2.2 _ le_sup_left hdisjY hdisjZ
    exact (ne_of_gt hlt) heq

/-! ### Section 2: Ambient Quotient Equivalence and Algorithm Correctness (Part 2) -/

private lemma padLeft_add {R : Type} [CommRing R] (m₁ m₂ : ℕ) (v₁ v₂ : Fin m₁ → R) :
    padLeft m₁ m₂ (v₁ + v₂) = padLeft m₁ m₂ v₁ + padLeft m₁ m₂ v₂ := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [padLeft]
  · simp [padLeft]

private lemma padLeft_smul {R : Type} [CommRing R] (m₁ m₂ : ℕ) (r : R) (v : Fin m₁ → R) :
    padLeft m₁ m₂ (r • v) = r • padLeft m₁ m₂ v := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [padLeft]
  · simp [padLeft]

private lemma padRight_add {R : Type} [CommRing R] (m₁ m₂ : ℕ) (w₁ w₂ : Fin m₂ → R) :
    padRight m₁ m₂ (w₁ + w₂) = padRight m₁ m₂ w₁ + padRight m₁ m₂ w₂ := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [padRight]
  · simp [padRight]

private lemma padRight_smul {R : Type} [CommRing R] (m₁ m₂ : ℕ) (r : R) (w : Fin m₂ → R) :
    padRight m₁ m₂ (r • w) = r • padRight m₁ m₂ w := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [padRight]
  · simp [padRight]

private lemma eq_padLeft_add_padRight {R : Type} [CommRing R] (m₁ m₂ : ℕ)
    (z : Fin (m₁ + m₂) → R) :
    z = padLeft m₁ m₂ (projLeft m₁ m₂ z) + padRight m₁ m₂ (projRight m₁ m₂ z) := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [padLeft, padRight, projLeft]
  · simp [padLeft, padRight, projRight]

private def ambientMap {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R) :
    (Fin (P₁.numGens + P₂.numGens) → R) →ₗ[R] P₁.Mod × P₂.Mod where
  toFun z := (P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens z),
              P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens z))
  map_add' z₁ z₂ := by
    refine Prod.ext ?_ ?_
    · change P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens z₁ +
        projLeft P₁.numGens P₂.numGens z₂) = _
      exact map_add P₁.relSubmodule.mkQ _ _
    · change P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens z₁ +
        projRight P₁.numGens P₂.numGens z₂) = _
      exact map_add P₂.relSubmodule.mkQ _ _
  map_smul' r z := by
    refine Prod.ext ?_ ?_
    · change P₁.relSubmodule.mkQ (r • projLeft P₁.numGens P₂.numGens z) = _
      exact map_smul P₁.relSubmodule.mkQ r _
    · change P₂.relSubmodule.mkQ (r • projRight P₁.numGens P₂.numGens z) = _
      exact map_smul P₂.relSubmodule.mkQ r _

private lemma ambientMap_surjective {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R) :
    Function.Surjective (ambientMap P₁ P₂) := by
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P₁.relSubmodule x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective P₂.relSubmodule y
  refine ⟨Fin.addCases v w, ?_⟩
  ext
  · change P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens (Fin.addCases v w)) =
      P₁.relSubmodule.mkQ v
    congr 1; ext i; simp [projLeft]
  · change P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens (Fin.addCases v w)) =
      P₂.relSubmodule.mkQ w
    congr 1; ext j; simp [projRight]

private lemma ambientMap_ker {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R) :
    LinearMap.ker (ambientMap P₁ P₂) = Submodule.span R {v | v ∈ ambientRels P₁ P₂} := by
  apply le_antisymm
  · intro z hz
    change z ∈ LinearMap.ker (ambientMap P₁ P₂) at hz
    rw [LinearMap.mem_ker, Prod.ext_iff] at hz
    have h1 : projLeft P₁.numGens P₂.numGens z ∈ P₁.relSubmodule :=
      (Submodule.Quotient.mk_eq_zero P₁.relSubmodule).mp hz.1
    have h2 : projRight P₁.numGens P₂.numGens z ∈ P₂.relSubmodule :=
      (Submodule.Quotient.mk_eq_zero P₂.relSubmodule).mp hz.2
    rw [eq_padLeft_add_padRight P₁.numGens P₂.numGens z]
    apply Submodule.add_mem
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ h1
      · intro r hr
        apply Submodule.subset_span
        simp [ambientRels]
        exact Or.inl ⟨r, hr, rfl⟩
      · have : padLeft P₁.numGens P₂.numGens (0 : Fin P₁.numGens → R) = 0 := by
          ext i; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [padLeft]
        rw [this]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [padLeft_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [padLeft_smul]; exact Submodule.smul_mem _ c ha
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ h2
      · intro r hr
        apply Submodule.subset_span
        simp [ambientRels]
        exact Or.inr ⟨r, hr, rfl⟩
      · have : padRight P₁.numGens P₂.numGens (0 : Fin P₂.numGens → R) = 0 := by
          ext i; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [padRight]
        rw [this]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [padRight_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [padRight_smul]; exact Submodule.smul_mem _ c ha
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_ofPred_eq, ambientRels, List.mem_append, List.mem_map] at hz
    change z ∈ LinearMap.ker (ambientMap P₁ P₂)
    rw [LinearMap.mem_ker, Prod.ext_iff]
    rcases hz with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · constructor
      · have hpl : projLeft P₁.numGens P₂.numGens (padLeft P₁.numGens P₂.numGens r) = r := by
          ext i; simp [projLeft, padLeft]
        change P₁.relSubmodule.mkQ _ = 0
        rw [hpl]
        exact (Submodule.Quotient.mk_eq_zero P₁.relSubmodule).mpr (Submodule.subset_span hr)
      · have hpr : projRight P₁.numGens P₂.numGens (padLeft P₁.numGens P₂.numGens r) = 0 := by
          ext j; simp [projRight, padLeft]
        change P₂.relSubmodule.mkQ _ = 0
        rw [hpr, map_zero]
    · constructor
      · have hpl : projLeft P₁.numGens P₂.numGens (padRight P₁.numGens P₂.numGens r) = 0 := by
          ext i; simp [projLeft, padRight]
        change P₁.relSubmodule.mkQ _ = 0
        rw [hpl, map_zero]
      · have hpr : projRight P₁.numGens P₂.numGens (padRight P₁.numGens P₂.numGens r) = r := by
          ext j; simp [projRight, padRight]
        change P₂.relSubmodule.mkQ _ = 0
        rw [hpr]
        exact (Submodule.Quotient.mk_eq_zero P₂.relSubmodule).mpr (Submodule.subset_span hr)

private lemma map_leftFactorGens {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R) :
    (Submodule.span R {v | v ∈ leftFactorGens P₁.numGens P₂.numGens}).map (ambientMap P₁ P₂) =
      LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro z hz
    simp only [Set.mem_ofPred_eq, leftFactorGens, List.mem_ofFn] at hz
    rcases hz with ⟨i, rfl⟩
    refine ⟨P₁.relSubmodule.mkQ (Pi.single i 1), ?_⟩
    ext
    · change P₁.relSubmodule.mkQ (Pi.single i 1) =
        P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens
          (padLeft P₁.numGens P₂.numGens (Pi.single i 1)))
      congr 1; ext a; simp [projLeft, padLeft]
    · change (0 : P₂.Mod) =
        P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens
          (padLeft P₁.numGens P₂.numGens (Pi.single i 1)))
      have : projRight P₁.numGens P₂.numGens
          (padLeft P₁.numGens P₂.numGens (Pi.single i (1 : R))) = 0 := by
        ext j; simp [projRight, padLeft]
      rw [this, map_zero]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P₁.relSubmodule x
    refine ⟨padLeft P₁.numGens P₂.numGens v, ?_, ?_⟩
    · have hv : padLeft P₁.numGens P₂.numGens v =
          ∑ i : Fin P₁.numGens, v i • padLeft P₁.numGens P₂.numGens (Pi.single i 1) := by
        ext a
        refine Fin.addCases (fun i => ?_) (fun j => ?_) a
        · simp [padLeft, Finset.sum_apply, Pi.single_apply]
        · simp [padLeft, Finset.sum_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (v i) (Submodule.subset_span ?_)
      simp [leftFactorGens]
    · ext
      · change P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens
          (padLeft P₁.numGens P₂.numGens v)) = P₁.relSubmodule.mkQ v
        congr 1; ext i; simp [projLeft, padLeft]
      · change P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens
          (padLeft P₁.numGens P₂.numGens v)) = 0
        have : projRight P₁.numGens P₂.numGens (padLeft P₁.numGens P₂.numGens v) = 0 := by
          ext j; simp [projRight, padLeft]
        rw [this, map_zero]

private lemma map_rightFactorGens {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R) :
    (Submodule.span R {v | v ∈ rightFactorGens P₁.numGens P₂.numGens}).map (ambientMap P₁ P₂) =
      LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro z hz
    simp only [Set.mem_ofPred_eq, rightFactorGens, List.mem_ofFn] at hz
    rcases hz with ⟨j, rfl⟩
    refine ⟨P₂.relSubmodule.mkQ (Pi.single j 1), ?_⟩
    ext
    · change (0 : P₁.Mod) =
        P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens
          (padRight P₁.numGens P₂.numGens (Pi.single j 1)))
      have : projLeft P₁.numGens P₂.numGens
          (padRight P₁.numGens P₂.numGens (Pi.single j (1 : R))) = 0 := by
        ext i; simp [projLeft, padRight]
      rw [this, map_zero]
    · change P₂.relSubmodule.mkQ (Pi.single j 1) =
        P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens
          (padRight P₁.numGens P₂.numGens (Pi.single j 1)))
      congr 1; ext b; simp [projRight, padRight]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective P₂.relSubmodule y
    refine ⟨padRight P₁.numGens P₂.numGens w, ?_, ?_⟩
    · have hw : padRight P₁.numGens P₂.numGens w =
          ∑ j : Fin P₂.numGens, w j • padRight P₁.numGens P₂.numGens (Pi.single j 1) := by
        ext a
        refine Fin.addCases (fun i => ?_) (fun j => ?_) a
        · simp [padRight, Finset.sum_apply]
        · simp [padRight, Finset.sum_apply, Pi.single_apply]
      rw [hw]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (w j) (Submodule.subset_span ?_)
      simp [rightFactorGens]
    · ext
      · change P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens
          (padRight P₁.numGens P₂.numGens w)) = 0
        have : projLeft P₁.numGens P₂.numGens (padRight P₁.numGens P₂.numGens w) = 0 := by
          ext i; simp [projLeft, padRight]
        rw [this, map_zero]
      · change P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens
          (padRight P₁.numGens P₂.numGens w)) = P₂.relSubmodule.mkQ w
        congr 1; ext j; simp [projRight, padRight]

private lemma map_graphVecs {R : Type} [CommRing R] {P_N P₁ P₂ : FinPresentation R}
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (hA₁ : MatrixValid P_N P₁ A₁) (hA₂ : MatrixValid P_N P₂ A₂) :
    (Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂)}).map (ambientMap P₁ P₂) =
      LinearMap.range ((matrixInducedMap P_N P₁ A₁ hA₁).prod (matrixInducedMap P_N P₂ A₂ hA₂)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro z hz
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hz
    rcases hz with ⟨j, rfl⟩
    refine ⟨P_N.relSubmodule.mkQ (Pi.single j 1), ?_⟩
    ext
    · change P₁.relSubmodule.mkQ (Matrix.mulVecLin A₁ (Pi.single j 1)) =
        P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens (graphVecs A₁ A₂ j))
      congr 1; ext i
      simp [projLeft, graphVecs, Matrix.mulVec, dotProduct, Pi.single_apply]
    · change P₂.relSubmodule.mkQ (Matrix.mulVecLin A₂ (Pi.single j 1)) =
        P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens (graphVecs A₁ A₂ j))
      congr 1; ext i
      simp [projRight, graphVecs, Matrix.mulVec, dotProduct, Pi.single_apply]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P_N.relSubmodule x
    refine ⟨∑ j : Fin P_N.numGens, v j • graphVecs A₁ A₂ j, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (v j) (Submodule.subset_span ?_)
      simp
    · ext
      · change P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens
          (∑ j, v j • graphVecs A₁ A₂ j)) = P₁.relSubmodule.mkQ (Matrix.mulVecLin A₁ v)
        congr 1; ext i
        simp [projLeft, graphVecs, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
      · change P₂.relSubmodule.mkQ (projRight P₁.numGens P₂.numGens
          (∑ j, v j • graphVecs A₁ A₂ j)) = P₂.relSubmodule.mkQ (Matrix.mulVecLin A₂ v)
        congr 1; ext i
        simp [projRight, graphVecs, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Quotient isomorphism `(Fin m → R) ⧸ span(xList) ≃ₗ[R] (P₁.Mod × P₂.Mod) ⧸ X'` when
`span(ambientRels P₁ P₂) ≤ span(xList)` and `X' = span(xList).map (ambientMap P₁ P₂)`. -/
private noncomputable def quotAmbientEquiv {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R)
    (xList : List (Fin (P₁.numGens + P₂.numGens) → R))
    (hle : Submodule.span R {v | v ∈ ambientRels P₁ P₂} ≤ Submodule.span R {v | v ∈ xList}) :
    ((Fin (P₁.numGens + P₂.numGens) → R) ⧸ Submodule.span R {v | v ∈ xList}) ≃ₗ[R]
      ((P₁.Mod × P₂.Mod) ⧸ (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂)) := by
  let X' := (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂)
  let f : (Fin (P₁.numGens + P₂.numGens) → R) →ₗ[R] ((P₁.Mod × P₂.Mod) ⧸ X') :=
    X'.mkQ.comp (ambientMap P₁ P₂)
  have hsurj : Function.Surjective f :=
    (Submodule.Quotient.mk_surjective X').comp (ambientMap_surjective P₁ P₂)
  have hker : LinearMap.ker f = Submodule.span R {v | v ∈ xList} := by
    ext z
    rw [LinearMap.mem_ker]
    change X'.mkQ (ambientMap P₁ P₂ z) = 0 ↔ z ∈ Submodule.span R {v | v ∈ xList}
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z', hz', heq⟩
      have hdiff : z - z' ∈ LinearMap.ker (ambientMap P₁ P₂) := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero, heq]
      rw [ambientMap_ker] at hdiff
      have := Submodule.add_mem _ (hle hdiff) hz'
      simpa using this
    · intro hz
      exact ⟨z, hz, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)

private lemma quotAmbientEquiv_mkQ {R : Type} [CommRing R] (P₁ P₂ : FinPresentation R)
    (xList : List (Fin (P₁.numGens + P₂.numGens) → R))
    (hle : Submodule.span R {v | v ∈ ambientRels P₁ P₂} ≤ Submodule.span R {v | v ∈ xList})
    (z : Fin (P₁.numGens + P₂.numGens) → R) :
    quotAmbientEquiv P₁ P₂ xList hle ((Submodule.span R {v | v ∈ xList}).mkQ z) =
      ((Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂)).mkQ (ambientMap P₁ P₂ z) := by
  rfl

private lemma findWitnessForPrime_some {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) {m : ℕ}
    {xList yList zList : List (Fin m → R)} {pGens : List R} {w : Fin m → R}
    (hp : pGens ∈ ops.assPrimes m xList)
    (hfind : findWitnessForPrime ops xList yList zList pGens = some w) :
    let U := Submodule.span R {v | v ∈ xList}
    let P := Ideal.span {r | r ∈ pGens}
    P.IsPrime ∧
    (∀ r ∈ P, r • w ∈ U) ∧
    (∀ r : R, r • w ∈ U ⊔ Submodule.span R {v | v ∈ yList} → r ∈ P) ∧
    (∀ r : R, r • w ∈ U ⊔ Submodule.span R {v | v ∈ zList} → r ∈ P) := by
  intro U P
  have hPass : P ∈ associatedPrimes R ((Fin m → R) ⧸ U) := ops.h_ass_mem m xList pGens hp
  have hP_prime : P.IsPrime := hPass.toIsPrime
  have hspan_append : ∀ l : List (Fin m → R),
      Submodule.span R {v | v ∈ xList ++ l} = U ⊔ Submodule.span R {v | v ∈ l} := by
    intro l
    rw [← Submodule.span_union]
    congr 1; ext v; simp
  dsimp only [findWitnessForPrime] at hfind
  set cands := ops.colonGens m xList pGens
  cases hY : cands.find? (fun u => ops.colonSubPrime m (xList ++ yList) u pGens) with
  | none => rw [hY] at hfind; simp at hfind
  | some wY =>
    cases hZ : cands.find? (fun u => ops.colonSubPrime m (xList ++ zList) u pGens) with
    | none => rw [hY, hZ] at hfind; simp at hfind
    | some wZ =>
      rw [hY, hZ] at hfind
      dsimp only at hfind
      have hwY_mem : wY ∈ cands := List.mem_of_find?_eq_some hY
      have hwZ_mem : wZ ∈ cands := List.mem_of_find?_eq_some hZ
      have hwY_subY : ∀ r : R, r • wY ∈ U ⊔ Submodule.span R {v | v ∈ yList} → r ∈ P := by
        have ht := List.find?_some hY
        rw [ops.h_colonSubPrime, hspan_append] at ht
        exact ht
      have hwZ_subZ : ∀ r : R, r • wZ ∈ U ⊔ Submodule.span R {v | v ∈ zList} → r ∈ P := by
        have ht := List.find?_some hZ
        rw [ops.h_colonSubPrime, hspan_append] at ht
        exact ht
      have hcolon_mem : ∀ u ∈ cands, ∀ r ∈ P, r • u ∈ U := by
        intro u hu r hr
        have hu' : ∀ s ∈ pGens, s • u ∈ U := by
          have hmem : u ∈ (Submodule.span R {v | v ∈ cands} : Set (Fin m → R)) :=
            Submodule.subset_span hu
          rw [ops.h_colon] at hmem
          exact hmem
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · intro s hs; exact hu' s hs
        · rw [zero_smul]; exact U.zero_mem
        · intro a b _ _ ha hb; rw [add_smul]; exact U.add_mem ha hb
        · intro c a _ ha; rw [smul_eq_mul, mul_smul]; exact U.smul_mem c ha
      have hwY_P : ∀ r ∈ P, r • wY ∈ U := hcolon_mem wY hwY_mem
      have hwZ_P : ∀ r ∈ P, r • wZ ∈ U := hcolon_mem wZ hwZ_mem
      by_cases hYZ : ops.colonSubPrime m (xList ++ zList) wY pGens = true
      · rw [if_pos hYZ] at hfind
        injection hfind with hw
        subst hw
        rw [ops.h_colonSubPrime, hspan_append] at hYZ
        exact ⟨hP_prime, hwY_P, hwY_subY, hYZ⟩
      · rw [if_neg hYZ] at hfind
        by_cases hZY : ops.colonSubPrime m (xList ++ yList) wZ pGens = true
        · rw [if_pos hZY] at hfind
          injection hfind with hw
          subst hw
          rw [ops.h_colonSubPrime, hspan_append] at hZY
          exact ⟨hP_prime, hwZ_P, hZY, hwZ_subZ⟩
        · rw [if_neg hZY] at hfind
          injection hfind with hw
          subst hw
          have hnotZ : ¬ ∀ r : R, r • wY ∈ U ⊔ Submodule.span R {v | v ∈ zList} → r ∈ P := by
            intro h; exact hYZ ((ops.h_colonSubPrime _ _ _ _).mpr (by rwa [hspan_append]))
          have hnotY : ¬ ∀ r : R, r • wZ ∈ U ⊔ Submodule.span R {v | v ∈ yList} → r ∈ P := by
            intro h; exact hZY ((ops.h_colonSubPrime _ _ _ _).mpr (by rwa [hspan_append]))
          push Not at hnotZ hnotY
          rcases hnotZ with ⟨sZ, hsZ_mem, hsZ_notP⟩
          rcases hnotY with ⟨sY, hsY_mem, hsY_notP⟩
          refine ⟨hP_prime, fun r hr => by rw [smul_add]; exact U.add_mem (hwY_P r hr) (hwZ_P r hr),
            ?_, ?_⟩
          · intro r hr
            have h1 := Submodule.smul_mem _ sY hr
            have h2 : (sY * r) • wY + r • (sY • wZ) ∈ U ⊔ Submodule.span R {v | v ∈ yList} := by
              have heq : sY • (r • (wY + wZ)) = (sY * r) • wY + r • (sY • wZ) := by
                rw [smul_add, smul_add, ← mul_smul sY r wY, ← mul_smul sY r wZ,
                  ← mul_smul r sY wZ, mul_comm r sY]
              rwa [heq] at h1
            have h3 : (sY * r) • wY ∈ U ⊔ Submodule.span R {v | v ∈ yList} := by
              have := Submodule.sub_mem _ h2 (Submodule.smul_mem _ r hsY_mem)
              simpa using this
            exact (hP_prime.mem_or_mem (hwY_subY _ h3)).resolve_left hsY_notP
          · intro r hr
            have h1 := Submodule.smul_mem _ sZ hr
            have h2 : r • (sZ • wY) + (sZ * r) • wZ ∈ U ⊔ Submodule.span R {v | v ∈ zList} := by
              have heq : sZ • (r • (wY + wZ)) = r • (sZ • wY) + (sZ * r) • wZ := by
                rw [smul_add, smul_add, ← mul_smul sZ r wY, ← mul_smul sZ r wZ,
                  ← mul_smul r sZ wY, mul_comm r sZ]
              rwa [heq] at h1
            have h3 : (sZ * r) • wZ ∈ U ⊔ Submodule.span R {v | v ∈ zList} := by
              have := Submodule.sub_mem _ h2 (Submodule.smul_mem _ r hsZ_mem)
              simpa using this
            exact (hP_prime.mem_or_mem (hwZ_subZ _ h3)).resolve_left hsZ_notP

private lemma augmentStep_some_progress {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P₁ P₂ : FinPresentation R)
    {xList : List (Fin (P₁.numGens + P₂.numGens) → R)}
    (hle : Submodule.span R {v | v ∈ ambientRels P₁ P₂} ≤ Submodule.span R {v | v ∈ xList})
    (hXY : (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂) ⊓
        LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥)
    (hXZ : (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂) ⊓
        LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥)
    {w : Fin (P₁.numGens + P₂.numGens) → R}
    (hstep : augmentStep ops xList (leftFactorGens P₁.numGens P₂.numGens)
      (rightFactorGens P₁.numGens P₂.numGens) = some w) :
    Submodule.span R {v | v ∈ xList} < Submodule.span R {v | v ∈ w :: xList} ∧
    (Submodule.span R {v | v ∈ w :: xList}).map (ambientMap P₁ P₂) ⊓
      LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥ ∧
    (Submodule.span R {v | v ∈ w :: xList}).map (ambientMap P₁ P₂) ⊓
      LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥ := by
  dsimp only [augmentStep] at hstep
  obtain ⟨pGens, hp_mem, hfind⟩ := List.exists_of_findSome?_eq_some hstep
  obtain ⟨hP_prime, hwP, hwY, hwZ⟩ := findWitnessForPrime_some ops hp_mem hfind
  set U := Submodule.span R {v | v ∈ xList}
  set P := Ideal.span {r | r ∈ pGens}
  set X' := U.map (ambientMap P₁ P₂)
  set Y := LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod)
  set Z := LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod)
  have hUw : Submodule.span R {v | v ∈ w :: xList} = U ⊔ Submodule.span R {w} := by
    rw [sup_comm, ← Submodule.span_union]
    congr 1; ext v; simp
  have hmap_w : (U ⊔ Submodule.span R {w}).map (ambientMap P₁ P₂) =
      X' ⊔ Submodule.span R {ambientMap P₁ P₂ w} := by
    rw [Submodule.map_sup]
    change X' ⊔ (Submodule.span R {w}).map (ambientMap P₁ P₂) = _
    rw [Submodule.map_span, Set.image_singleton]
  have hw_notU : w ∉ U := by
    intro hwU
    have h1 : (1 : R) ∈ P := hwY 1 (by rw [one_smul]; exact Submodule.mem_sup_left hwU)
    exact hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hlt : U < U ⊔ Submodule.span R {w} := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_sup_left, fun heq => hw_notU ?_⟩
    have : Submodule.span R {w} ≤ U := by rw [heq]; exact le_sup_right
    exact this (Submodule.subset_span rfl)
  have hdisjY : (X' ⊔ Submodule.span R {ambientMap P₁ P₂ w}) ⊓ Y = ⊥ := by
    rw [lift_disjoint_iff hXY, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [Submodule.mem_span_singleton] at hv1
    rcases hv1 with ⟨r, rfl⟩
    rw [Submodule.mem_map] at hv2
    rcases hv2 with ⟨y, hyY, hyq⟩
    dsimp only [Y] at hyY
    rw [← map_leftFactorGens P₁ P₂, Submodule.mem_map] at hyY
    rcases hyY with ⟨y₀, hy₀, rfl⟩
    have hdiff : ambientMap P₁ P₂ (r • w - y₀) ∈ X' := by
      rw [← Submodule.Quotient.mk_eq_zero X']
      change X'.mkQ (ambientMap P₁ P₂ (r • w - y₀)) = 0
      rw [map_sub, map_smul, map_sub, map_smul]
      exact sub_eq_zero.mpr hyq.symm
    rcases hdiff with ⟨u, huU, hueq⟩
    have hker : r • w - y₀ - u ∈ LinearMap.ker (ambientMap P₁ P₂) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hueq]
    rw [ambientMap_ker] at hker
    have hrw_mem : r • w ∈ U ⊔ Submodule.span R {v | v ∈ leftFactorGens P₁.numGens P₂.numGens} := by
      have : r • w = (r • w - y₀ - u + u) + y₀ := by abel
      rw [this]
      exact Submodule.add_mem_sup (U.add_mem (hle hker) huU) hy₀
    have hrP : r ∈ P := hwY r hrw_mem
    have hrwU : r • w ∈ U := hwP r hrP
    have h0 : X'.mkQ (ambientMap P₁ P₂ (r • w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero X').mpr ⟨r • w, hrwU, rfl⟩
    rw [map_smul, map_smul] at h0
    rw [h0]; exact Submodule.zero_mem _
  have hdisjZ : (X' ⊔ Submodule.span R {ambientMap P₁ P₂ w}) ⊓ Z = ⊥ := by
    rw [lift_disjoint_iff hXZ, eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    rcases hv with ⟨hv1, hv2⟩
    rw [Submodule.mem_span_singleton] at hv1
    rcases hv1 with ⟨r, rfl⟩
    rw [Submodule.mem_map] at hv2
    rcases hv2 with ⟨z, hzZ, hzq⟩
    dsimp only [Z] at hzZ
    rw [← map_rightFactorGens P₁ P₂, Submodule.mem_map] at hzZ
    rcases hzZ with ⟨z₀, hz₀, rfl⟩
    have hdiff : ambientMap P₁ P₂ (r • w - z₀) ∈ X' := by
      rw [← Submodule.Quotient.mk_eq_zero X']
      change X'.mkQ (ambientMap P₁ P₂ (r • w - z₀)) = 0
      rw [map_sub, map_smul, map_sub, map_smul]
      exact sub_eq_zero.mpr hzq.symm
    rcases hdiff with ⟨u, huU, hueq⟩
    have hker : r • w - z₀ - u ∈ LinearMap.ker (ambientMap P₁ P₂) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hueq]
    rw [ambientMap_ker] at hker
    have hrw_mem : r • w ∈
        U ⊔ Submodule.span R {v | v ∈ rightFactorGens P₁.numGens P₂.numGens} := by
      have : r • w = (r • w - z₀ - u + u) + z₀ := by abel
      rw [this]
      exact Submodule.add_mem_sup (U.add_mem (hle hker) huU) hz₀
    have hrP : r ∈ P := hwZ r hrw_mem
    have hrwU : r • w ∈ U := hwP r hrP
    have h0 : X'.mkQ (ambientMap P₁ P₂ (r • w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero X').mpr ⟨r • w, hrwU, rfl⟩
    rw [map_smul, map_smul] at h0
    rw [h0]; exact Submodule.zero_mem _
  rw [hUw, hmap_w]
  exact ⟨hlt, hdisjY, hdisjZ⟩

private lemma augmentStep_none_maximal {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P₁ P₂ : FinPresentation R)
    {xList : List (Fin (P₁.numGens + P₂.numGens) → R)}
    (hle : Submodule.span R {v | v ∈ ambientRels P₁ P₂} ≤ Submodule.span R {v | v ∈ xList})
    (hXY : (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂) ⊓
        LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥)
    (hXZ : (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂) ⊓
        LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥)
    (hnone : augmentStep ops xList (leftFactorGens P₁.numGens P₂.numGens)
      (rightFactorGens P₁.numGens P₂.numGens) = none) :
    IsMaximalDisjoint
      ((Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂))
      (LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod))
      (LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod)) := by
  classical
  by_contra hnotmax
  let m := P₁.numGens + P₂.numGens
  let U := Submodule.span R {v | v ∈ xList}
  let X' := U.map (ambientMap P₁ P₂)
  let Y := LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod)
  let Z := LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod)
  have : Module.Finite R (P₁.Mod × P₂.Mod) := by
    have hsurj : Function.Surjective (ambientMap P₁ P₂) := ambientMap_surjective P₁ P₂
    exact Module.Finite.of_surjective (ambientMap P₁ P₂) hsurj
  obtain ⟨P, hPass, hYcol, hZcol⟩ := (part1_theorem X' Y Z hXY hXZ).1.mp hnotmax
  let e := quotAmbientEquiv P₁ P₂ xList hle
  have hPassU : P ∈ associatedPrimes R ((Fin m → R) ⧸ U) :=
    associatedPrimes.subset_of_injective e.symm.injective hPass
  obtain ⟨pGens, hp_mem, hp_eq⟩ := ops.h_ass_complete m xList P hPassU
  have hfind_none : findWitnessForPrime ops xList (leftFactorGens P₁.numGens P₂.numGens)
      (rightFactorGens P₁.numGens P₂.numGens) pGens = none :=
    (List.findSome?_eq_none_iff.mp hnone) pGens hp_mem
  let cands := ops.colonGens m xList pGens
  let S : Finset ((P₁.Mod × P₂.Mod) ⧸ X') :=
    cands.toFinset.image (fun w => X'.mkQ (ambientMap P₁ P₂ w))
  have hS_eq : Submodule.span R (S : Set ((P₁.Mod × P₂.Mod) ⧸ X')) = primeTorsion P := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      simp only [S, Finset.coe_image, List.coe_toFinset, Set.mem_image,
        Set.mem_ofPred_eq] at hv
      rcases hv with ⟨w, hw_cands, rfl⟩
      intro r hr
      rw [← hp_eq] at hr
      have hw_col : ∀ s ∈ pGens, s • w ∈ U := by
        have hmem : w ∈ (Submodule.span R {u | u ∈ cands} : Set (Fin m → R)) :=
          Submodule.subset_span hw_cands
        rw [ops.h_colon] at hmem
        exact hmem
      have hrwU : r • w ∈ U := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · intro s hs; exact hw_col s hs
        · rw [zero_smul]; exact U.zero_mem
        · intro a b _ _ ha hb; rw [add_smul]; exact U.add_mem ha hb
        · intro c a _ ha; rw [smul_eq_mul, mul_smul]; exact U.smul_mem c ha
      have : r • X'.mkQ (ambientMap P₁ P₂ w) = X'.mkQ (ambientMap P₁ P₂ (r • w)) := by
        rw [map_smul, map_smul]
      rw [this]
      exact (Submodule.Quotient.mk_eq_zero X').mpr ⟨r • w, hrwU, rfl⟩
    · intro v hv
      obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective X' v
      obtain ⟨w, rfl⟩ := ambientMap_surjective P₁ P₂ w₀
      have hw_col : ∀ s ∈ pGens, s • w ∈ U := by
        intro s hs
        have hsP : s ∈ P := by rw [← hp_eq]; exact Ideal.subset_span hs
        have h0 : X'.mkQ (ambientMap P₁ P₂ (s • w)) = 0 := by
          rw [map_smul, map_smul]; exact hv s hsP
        have hmemX : ambientMap P₁ P₂ (s • w) ∈ X' :=
          (Submodule.Quotient.mk_eq_zero X').mp h0
        rcases hmemX with ⟨u, huU, hueq⟩
        have hker : s • w - u ∈ LinearMap.ker (ambientMap P₁ P₂) := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hueq]
        rw [ambientMap_ker] at hker
        have := U.add_mem (hle hker) huU
        simpa using this
      have hw_span : w ∈ Submodule.span R {u | u ∈ cands} := by
        change w ∈ (Submodule.span R {u | u ∈ cands} : Set (Fin m → R))
        rw [ops.h_colon]
        exact hw_col
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
      · intro u hu
        apply Submodule.subset_span
        simp only [S, Finset.coe_image, List.coe_toFinset, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨u, hu, rfl⟩
      · simp
      · intro a b _ _ ha hb
        change X'.mkQ (ambientMap P₁ P₂ (a + b)) ∈ _
        rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        change X'.mkQ (ambientMap P₁ P₂ (c • a)) ∈ _
        rw [map_smul, map_smul]; exact Submodule.smul_mem _ c ha
  obtain ⟨vY, hvYS, hvY_col⟩ := exists_gen_colon_le hPass.toIsPrime hS_eq hYcol
  obtain ⟨vZ, hvZS, hvZ_col⟩ := exists_gen_colon_le hPass.toIsPrime hS_eq hZcol
  simp only [S, Finset.mem_image, List.mem_toFinset] at hvYS hvZS
  rcases hvYS with ⟨wY, hwY_cands, rfl⟩
  rcases hvZS with ⟨wZ, hwZ_cands, rfl⟩
  have hboolY : ops.colonSubPrime m (xList ++ leftFactorGens P₁.numGens P₂.numGens) wY pGens =
      true := by
    rw [ops.h_colonSubPrime, hp_eq]
    intro r hr
    apply hvY_col
    rw [Submodule.mem_colon_singleton]
    have hspan_app : Submodule.span R {v | v ∈ xList ++ leftFactorGens P₁.numGens P₂.numGens} =
        U ⊔ Submodule.span R {v | v ∈ leftFactorGens P₁.numGens P₂.numGens} := by
      rw [← Submodule.span_union]; congr 1; ext v; simp
    rw [hspan_app, Submodule.mem_sup] at hr
    rcases hr with ⟨u, huU, y₀, hy₀, hsum⟩
    have hyY : ambientMap P₁ P₂ y₀ ∈ Y := by
      dsimp only [Y]; rw [← map_leftFactorGens P₁ P₂]; exact ⟨y₀, hy₀, rfl⟩
    refine ⟨ambientMap P₁ P₂ y₀, hyY, ?_⟩
    have h1 : ambientMap P₁ P₂ (r • wY) = ambientMap P₁ P₂ u + ambientMap P₁ P₂ y₀ := by
      rw [← hsum, map_add]
    have hu0 : X'.mkQ (ambientMap P₁ P₂ u) = 0 :=
      (Submodule.Quotient.mk_eq_zero X').mpr ⟨u, huU, rfl⟩
    rw [← map_smul, ← map_smul, h1, map_add, hu0, zero_add]
  have hboolZ : ops.colonSubPrime m (xList ++ rightFactorGens P₁.numGens P₂.numGens) wZ pGens =
      true := by
    rw [ops.h_colonSubPrime, hp_eq]
    intro r hr
    apply hvZ_col
    rw [Submodule.mem_colon_singleton]
    have hspan_app : Submodule.span R {v | v ∈ xList ++ rightFactorGens P₁.numGens P₂.numGens} =
        U ⊔ Submodule.span R {v | v ∈ rightFactorGens P₁.numGens P₂.numGens} := by
      rw [← Submodule.span_union]; congr 1; ext v; simp
    rw [hspan_app, Submodule.mem_sup] at hr
    rcases hr with ⟨u, huU, z₀, hz₀, hsum⟩
    have hzZ : ambientMap P₁ P₂ z₀ ∈ Z := by
      dsimp only [Z]; rw [← map_rightFactorGens P₁ P₂]; exact ⟨z₀, hz₀, rfl⟩
    refine ⟨ambientMap P₁ P₂ z₀, hzZ, ?_⟩
    have h1 : ambientMap P₁ P₂ (r • wZ) = ambientMap P₁ P₂ u + ambientMap P₁ P₂ z₀ := by
      rw [← hsum, map_add]
    have hu0 : X'.mkQ (ambientMap P₁ P₂ u) = 0 :=
      (Submodule.Quotient.mk_eq_zero X').mpr ⟨u, huU, rfl⟩
    rw [← map_smul, ← map_smul, h1, map_add, hu0, zero_add]
  have hfindY : (cands.find? (fun u =>
      ops.colonSubPrime m (xList ++ leftFactorGens P₁.numGens P₂.numGens) u pGens)).isSome :=
    List.find?_isSome.mpr ⟨wY, hwY_cands, hboolY⟩
  have hfindZ : (cands.find? (fun u =>
      ops.colonSubPrime m (xList ++ rightFactorGens P₁.numGens P₂.numGens) u pGens)).isSome :=
    List.find?_isSome.mpr ⟨wZ, hwZ_cands, hboolZ⟩
  obtain ⟨aY, haY⟩ := Option.isSome_iff_exists.mp hfindY
  obtain ⟨aZ, haZ⟩ := Option.isSome_iff_exists.mp hfindZ
  dsimp only [findWitnessForPrime] at hfind_none
  change (match cands.find? _, cands.find? _ with
    | some _, some _ => _
    | _, _ => none) = none at hfind_none
  rw [haY, haZ] at hfind_none
  dsimp only at hfind_none
  split_ifs at hfind_none

private lemma iterateExtra_terminates {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (extra₀ : List (Fin (P₁.numGens + P₂.numGens) → R))
    (hXY₀ : (Submodule.span R
        {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ extra₀ ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥)
    (hXZ₀ : (Submodule.span R
        {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ extra₀ ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥) :
    ∃ steps : ℕ,
      let extra := iterateExtra ops P_N P₁ P₂ A₁ A₂ steps extra₀
      let xList := List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂
      augmentStep ops xList (leftFactorGens P₁.numGens P₂.numGens)
        (rightFactorGens P₁.numGens P₂.numGens) = none ∧
      (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂) ⊓
        LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥ ∧
      (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂) ⊓
        LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥ := by
  let m := P₁.numGens + P₂.numGens
  have : IsNoetherian R (Fin m → R) := isNoetherian_of_isNoetherianRing_of_finite R (Fin m → R)
  have hwf : WellFounded ((· > ·) : Submodule R (Fin m → R) → Submodule R (Fin m → R) → Prop) :=
    wellFounded_gt
  suffices h : ∀ (U : Submodule R (Fin m → R))
      (extra : List (Fin m → R)),
      U = Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂} →
      U.map (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥ →
      U.map (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥ →
      ∃ steps : ℕ,
        let ex := iterateExtra ops P_N P₁ P₂ A₁ A₂ steps extra
        let xL := List.ofFn (graphVecs A₁ A₂) ++ ex ++ ambientRels P₁ P₂
        augmentStep ops xL (leftFactorGens P₁.numGens P₂.numGens)
          (rightFactorGens P₁.numGens P₂.numGens) = none ∧
        (Submodule.span R {v | v ∈ xL}).map (ambientMap P₁ P₂) ⊓
          LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥ ∧
        (Submodule.span R {v | v ∈ xL}).map (ambientMap P₁ P₂) ⊓
          LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥ by
    exact h _ extra₀ rfl hXY₀ hXZ₀
  intro U
  induction U using hwf.induction with
  | h U ih =>
  intro extra hU hXY hXZ
  subst hU
  set xL := List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂
  cases hstep : augmentStep ops xL (leftFactorGens P₁.numGens P₂.numGens)
      (rightFactorGens P₁.numGens P₂.numGens) with
  | none =>
    exact ⟨0, hstep, hXY, hXZ⟩
  | some w =>
    have hle : Submodule.span R {v | v ∈ ambientRels P₁ P₂} ≤ Submodule.span R {v | v ∈ xL} := by
      apply Submodule.span_mono
      intro v hv; exact List.mem_append_right _ hv
    obtain ⟨hlt, hXY', hXZ'⟩ := augmentStep_some_progress ops P₁ P₂ hle hXY hXZ hstep
    have hspan_eq :
        Submodule.span R
          {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ (w :: extra) ++ ambientRels P₁ P₂} =
        Submodule.span R {v | v ∈ w :: xL} := by
      congr 1; ext v; simp [xL]; tauto
    rw [← hspan_eq] at hlt hXY' hXZ'
    obtain ⟨steps, h1, h2, h3⟩ := ih _ hlt (w :: extra) rfl hXY' hXZ'
    have hiter : iterateExtra ops P_N P₁ P₂ A₁ A₂ (steps + 1) extra =
        iterateExtra ops P_N P₁ P₂ A₁ A₂ steps (w :: extra) := by
      dsimp only [iterateExtra]
      change (match augmentStep ops xL _ _ with | none => _ | some _ => _) = _
      rw [hstep]
    refine ⟨steps + 1, ?_⟩
    dsimp only
    rw [hiter]
    exact ⟨h1, h2, h3⟩

private lemma presentation_correct {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (hA₁ : MatrixValid P_N P₁ A₁) (hA₂ : MatrixValid P_N P₂ A₂)
    (hι₁ : Function.Injective (matrixInducedMap P_N P₁ A₁ hA₁))
    (extra : List (Fin (P₁.numGens + P₂.numGens) → R))
    (hnone : augmentStep ops (List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂)
      (leftFactorGens P₁.numGens P₂.numGens)
      (rightFactorGens P₁.numGens P₂.numGens) = none)
    (hXY : (Submodule.span R
        {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥)
    (hXZ : (Submodule.span R
        {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥) :
    ExtraProducesMaximal ops P_N P₁ P₂ A₁ A₂ hA₁ hA₂ extra := by
  refine ⟨hnone, ?_⟩
  set P_K := buildPresentation ops P_N P₁ P₂ A₁ A₂ extra
  set J := inclMatrixN (R := R) P_N.numGens extra.length
  set B₁ := projMatrix1 P_N P₁ P₂ A₁ A₂ extra
  set B₂ := projMatrix2 P_N P₁ P₂ A₁ A₂ extra
  let kGens : Fin (P_N.numGens + extra.length) → (Fin (P₁.numGens + P₂.numGens) → R) :=
    Fin.addCases (graphVecs A₁ A₂) extra.get
  let uRels := ambientRels P₁ P₂
  let allGens : Fin ((P_N.numGens + extra.length) + uRels.length) →
      (Fin (P₁.numGens + P₂.numGens) → R) :=
    Fin.addCases kGens uRels.get
  let Φ : (Fin (P_N.numGens + extra.length) → R) →ₗ[R] (P₁.Mod × P₂.Mod) :=
    (ambientMap P₁ P₂).comp (Fintype.linearCombination R kGens)
  have hΦ_fst : ∀ c, (Φ c).1 = P₁.relSubmodule.mkQ (Matrix.mulVecLin B₁ c) := by
    intro c
    change P₁.relSubmodule.mkQ
      (projLeft P₁.numGens P₂.numGens (Fintype.linearCombination R kGens c)) =
      P₁.relSubmodule.mkQ (Matrix.mulVecLin B₁ c)
    congr 1; ext i
    simp [projLeft, Fintype.linearCombination_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      B₁, projMatrix1, kGens, mul_comm]
  have hΦ_snd : ∀ c, (Φ c).2 = P₂.relSubmodule.mkQ (Matrix.mulVecLin B₂ c) := by
    intro c
    change P₂.relSubmodule.mkQ
      (projRight P₁.numGens P₂.numGens (Fintype.linearCombination R kGens c)) =
      P₂.relSubmodule.mkQ (Matrix.mulVecLin B₂ c)
    congr 1; ext j
    simp [projRight, Fintype.linearCombination_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      B₂, projMatrix2, kGens, mul_comm]
  have hkerΦ_span : LinearMap.ker Φ =
      Submodule.span R {v | v ∈ buildPresentationRels ops P_N P₁ P₂ A₁ A₂ extra} := by
    apply le_antisymm
    · intro c hc
      rw [LinearMap.mem_ker] at hc
      have hmem_ker : Fintype.linearCombination R kGens c ∈ LinearMap.ker (ambientMap P₁ P₂) := hc
      rw [ambientMap_ker] at hmem_ker
      have hspan_u : Submodule.span R {v | v ∈ uRels} =
          LinearMap.range (Fintype.linearCombination R uRels.get) := by
        rw [Fintype.range_linearCombination]
        congr 1; ext v
        simp only [Set.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun h => List.mem_iff_get.mp h,
          fun ⟨i, hi⟩ => hi ▸ List.mem_iff_get.mpr ⟨i, rfl⟩⟩
      rw [hspan_u] at hmem_ker
      rcases hmem_ker with ⟨d, hd⟩
      let s : Fin ((P_N.numGens + extra.length) + uRels.length) → R := Fin.addCases c (-d)
      have hs_ker : s ∈ LinearMap.ker (Fintype.linearCombination R allGens) := by
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_add]
        have h1 : (∑ i : Fin (P_N.numGens + extra.length),
            s (Fin.castAdd uRels.length i) • allGens (Fin.castAdd uRels.length i)) =
            Fintype.linearCombination R kGens c := by
          simp [s, allGens, Fintype.linearCombination_apply]
        have h2 : (∑ j : Fin uRels.length,
            s (Fin.natAdd (P_N.numGens + extra.length) j) •
              allGens (Fin.natAdd (P_N.numGens + extra.length) j)) =
            -Fintype.linearCombination R uRels.get d := by
          simp [s, allGens, Fintype.linearCombination_apply, Finset.sum_neg_distrib]
        rw [h1, h2, hd, add_neg_cancel]
      rw [← ops.h_syzygy allGens] at hs_ker
      let pr : (Fin ((P_N.numGens + extra.length) + uRels.length) → R) →ₗ[R]
          (Fin (P_N.numGens + extra.length) → R) :=
        { toFun := fun t i => t (Fin.castAdd uRels.length i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hpr_s : pr s = c := by ext i; simp [pr, s]
      have hmem_map : c ∈ (Submodule.span R {t | t ∈ ops.syzygyGens allGens}).map pr :=
        ⟨s, hs_ker, hpr_s⟩
      rw [Submodule.map_span] at hmem_map
      have heq_set : pr '' {t | t ∈ ops.syzygyGens allGens} =
          {v | v ∈ buildPresentationRels ops P_N P₁ P₂ A₁ A₂ extra} := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, buildPresentationRels, pr,
          LinearMap.coe_mk, AddHom.coe_mk, allGens, kGens, uRels]
        exact List.mem_map.symm
      rwa [heq_set] at hmem_map
    · rw [Submodule.span_le]
      intro c hc
      simp only [Set.mem_ofPred_eq, buildPresentationRels, List.mem_map] at hc
      rcases hc with ⟨s, hs, rfl⟩
      have hs_ker : s ∈ LinearMap.ker (Fintype.linearCombination R allGens) := by
        rw [← ops.h_syzygy allGens]; exact Submodule.subset_span hs
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_add] at hs_ker
      change _ ∈ LinearMap.ker Φ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Fintype.linearCombination_apply]
      have hsum : (∑ i : Fin (P_N.numGens + extra.length),
          s (Fin.castAdd uRels.length i) • kGens i) =
          -(∑ j : Fin uRels.length,
            s (Fin.natAdd (P_N.numGens + extra.length) j) • uRels.get j) := by
        have : (∑ i, s (Fin.castAdd uRels.length i) • kGens i) +
            (∑ j, s (Fin.natAdd (P_N.numGens + extra.length) j) • uRels.get j) = 0 := by
          simpa [allGens] using hs_ker
        exact eq_neg_of_add_eq_zero_left this
      rw [hsum, map_neg, neg_eq_zero]
      change _ ∈ LinearMap.ker (ambientMap P₁ P₂)
      rw [ambientMap_ker]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_iff_get.mpr ⟨j, rfl⟩))
  have hkerΦ_iff : ∀ c : Fin (P_N.numGens + extra.length) → R,
      Φ c = 0 ↔ c ∈ P_K.relSubmodule := by
    intro c
    change c ∈ LinearMap.ker Φ ↔
      c ∈ Submodule.span R {v | v ∈ buildPresentationRels ops P_N P₁ P₂ A₁ A₂ extra}
    rw [hkerΦ_span]
  have hB₁ : MatrixValid P_K P₁ B₁ := by
    intro (c : Fin (P_N.numGens + extra.length) → R) hc
    have hmem : Φ c = 0 := (hkerΦ_iff c).mpr (Submodule.subset_span hc)
    have h1 : (Φ c).1 = 0 := congrArg Prod.fst hmem
    rw [hΦ_fst c] at h1
    exact (Submodule.Quotient.mk_eq_zero P₁.relSubmodule).mp h1
  have hB₂ : MatrixValid P_K P₂ B₂ := by
    intro (c : Fin (P_N.numGens + extra.length) → R) hc
    have hmem : Φ c = 0 := (hkerΦ_iff c).mpr (Submodule.subset_span hc)
    have h2 : (Φ c).2 = 0 := congrArg Prod.snd hmem
    rw [hΦ_snd c] at h2
    exact (Submodule.Quotient.mk_eq_zero P₂.relSubmodule).mp h2
  have hJ_mulVec : ∀ v : Fin P_N.numGens → R,
      Matrix.mulVecLin J v = Fin.addCases v (fun _ => 0) := by
    intro v
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [J, inclMatrixN, Matrix.mulVec, dotProduct]
    · simp [J, inclMatrixN, Matrix.mulVec, dotProduct,
        show ∀ x : Fin P_N.numGens, Fin.natAdd P_N.numGens b ≠ Fin.castAdd extra.length x from
          fun x h => by
            have := congrArg Fin.val h
            simp at this
            omega]
  have hΦ_J : ∀ v : Fin P_N.numGens → R,
      Φ (Matrix.mulVecLin J v) =
        (P₁.relSubmodule.mkQ (Matrix.mulVecLin A₁ v),
         P₂.relSubmodule.mkQ (Matrix.mulVecLin A₂ v)) := by
    intro v
    rw [hJ_mulVec]
    have hlin : Fintype.linearCombination R kGens (Fin.addCases v (fun _ => 0)) =
        ∑ j : Fin P_N.numGens, v j • graphVecs A₁ A₂ j := by
      rw [Fintype.linearCombination_apply, Fin.sum_univ_add]
      simp [kGens]
    change ambientMap P₁ P₂ (Fintype.linearCombination R kGens _) = _
    rw [hlin]
    ext
    · change P₁.relSubmodule.mkQ (projLeft P₁.numGens P₂.numGens (∑ j, v j • graphVecs A₁ A₂ j)) = _
      congr 1; ext i
      simp [projLeft, graphVecs, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
    · change P₂.relSubmodule.mkQ
        (projRight P₁.numGens P₂.numGens (∑ j, v j • graphVecs A₁ A₂ j)) = _
      congr 1; ext i
      simp [projRight, graphVecs, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hJ : MatrixValid P_N P_K J := by
    intro r hr
    refine (hkerΦ_iff (Matrix.mulVecLin J r)).mp ?_
    rw [hΦ_J, Prod.ext_iff]
    exact ⟨(Submodule.Quotient.mk_eq_zero P₁.relSubmodule).mpr (hA₁ r hr),
           (Submodule.Quotient.mk_eq_zero P₂.relSubmodule).mpr (hA₂ r hr)⟩
  have hcomp₁ : (matrixInducedMap P_K P₁ B₁ hB₁).comp (matrixInducedMap P_N P_K J hJ) =
      matrixInducedMap P_N P₁ A₁ hA₁ := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P_N.relSubmodule x
    change P₁.relSubmodule.mkQ (Matrix.mulVecLin B₁ (Matrix.mulVecLin J v)) =
      P₁.relSubmodule.mkQ (Matrix.mulVecLin A₁ v)
    rw [← hΦ_fst, hΦ_J]
  have hcomp₂ : (matrixInducedMap P_K P₂ B₂ hB₂).comp (matrixInducedMap P_N P_K J hJ) =
      matrixInducedMap P_N P₂ A₂ hA₂ := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P_N.relSubmodule x
    change P₂.relSubmodule.mkQ (Matrix.mulVecLin B₂ (Matrix.mulVecLin J v)) =
      P₂.relSubmodule.mkQ (Matrix.mulVecLin A₂ v)
    rw [← hΦ_snd, hΦ_J]
  have hJ_inj : Function.Injective (matrixInducedMap P_N P_K J hJ) := by
    intro x y hxy
    apply hι₁
    have := congrArg (matrixInducedMap P_K P₁ B₁ hB₁) hxy
    change ((matrixInducedMap P_K P₁ B₁ hB₁).comp (matrixInducedMap P_N P_K J hJ)) x =
      ((matrixInducedMap P_K P₁ B₁ hB₁).comp (matrixInducedMap P_N P_K J hJ)) y at this
    rwa [hcomp₁] at this
  -- Range of Φ equals X' = span(xList).map (ambientMap P₁ P₂)
  set xList := List.ofFn (graphVecs A₁ A₂) ++ extra ++ ambientRels P₁ P₂
  set X' := (Submodule.span R {v | v ∈ xList}).map (ambientMap P₁ P₂)
  have hrangeΦ : LinearMap.range Φ = X' := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      refine ⟨Fintype.linearCombination R kGens c, ?_, rfl⟩
      rw [Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ (c t) (Submodule.subset_span ?_)
      refine Fin.addCases (fun j => ?_) (fun i => ?_) t
      · simp [xList, kGens]
      · simp [xList, kGens]
    · rintro _ ⟨z, hz, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro v hv
        simp only [Set.mem_ofPred_eq, xList, List.mem_append, List.mem_ofFn] at hv
        rcases hv with (⟨j, rfl⟩ | hv_ex) | hv_u
        · refine ⟨Pi.single (Fin.castAdd extra.length j) 1, ?_⟩
          change ambientMap P₁ P₂ (Fintype.linearCombination R kGens _) = _
          simp [Fintype.linearCombination_apply, kGens]
        · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hv_ex
          refine ⟨Pi.single (Fin.natAdd P_N.numGens idx) 1, ?_⟩
          change ambientMap P₁ P₂ (Fintype.linearCombination R kGens _) = _
          simp [Fintype.linearCombination_apply, kGens]
        · refine ⟨0, ?_⟩
          rw [map_zero]
          have : v ∈ LinearMap.ker (ambientMap P₁ P₂) := by
            rw [ambientMap_ker]; exact Submodule.subset_span hv_u
          exact this.symm
      · exact ⟨0, by simp⟩
      · intro a b _ _ ha hb
        rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        rw [map_smul]; exact Submodule.smul_mem _ r ha
  -- The product map (B₁, B₂) : P_K.Mod → P₁.Mod × P₂.Mod is injective with range X'!
  let prodB : P_K.Mod →ₗ[R] (P₁.Mod × P₂.Mod) :=
    (matrixInducedMap P_K P₁ B₁ hB₁).prod (matrixInducedMap P_K P₂ B₂ hB₂)
  have hprodB_mk : ∀ c, prodB (P_K.relSubmodule.mkQ c) = Φ c := by
    intro c
    ext
    · exact (hΦ_fst c).symm
    · exact (hΦ_snd c).symm
  have hprodB_inj : Function.Injective prodB := by
    intro x y hxy
    have hx : prodB (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨c, hc_eq⟩ := Submodule.Quotient.mk_surjective P_K.relSubmodule (x - y)
    change P_K.relSubmodule.mkQ c = x - y at hc_eq
    rw [← hc_eq, hprodB_mk] at hx
    have hc : c ∈ P_K.relSubmodule := (hkerΦ_iff c).mp hx
    exact sub_eq_zero.mp (hc_eq ▸ (Submodule.Quotient.mk_eq_zero P_K.relSubmodule).mpr hc)
  have hprodB_range : LinearMap.range prodB = X' := by
    rw [← hrangeΦ]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective P_K.relSubmodule x
      exact ⟨c, (hprodB_mk c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨P_K.relSubmodule.mkQ c, hprodB_mk c⟩
  have hle_amb : Submodule.span R {v | v ∈ ambientRels P₁ P₂} ≤
      Submodule.span R {v | v ∈ xList} := by
    apply Submodule.span_mono; intro v hv; exact List.mem_append_right _ hv
  have hmaxX' : IsMaximalDisjoint X'
      (LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod))
      (LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod)) :=
    augmentStep_none_maximal ops P₁ P₂ hle_amb hXY hXZ hnone
  have hB₁_inj : Function.Injective (matrixInducedMap P_K P₁ B₁ hB₁) := by
    intro x y hxy
    have hx : matrixInducedMap P_K P₁ B₁ hB₁ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmem : prodB (x - y) ∈ X' ⊓ LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) :=
      ⟨hprodB_range ▸ ⟨x - y, rfl⟩,
       ⟨matrixInducedMap P_K P₂ B₂ hB₂ (x - y), Prod.ext hx.symm rfl⟩⟩
    rw [hmaxX'.2.1, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp (hprodB_inj (hmem.trans (map_zero prodB).symm))
  have hB₂_inj : Function.Injective (matrixInducedMap P_K P₂ B₂ hB₂) := by
    intro x y hxy
    have hx : matrixInducedMap P_K P₂ B₂ hB₂ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hmem : prodB (x - y) ∈ X' ⊓ LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) :=
      ⟨hprodB_range ▸ ⟨x - y, rfl⟩,
       ⟨matrixInducedMap P_K P₁ B₁ hB₁ (x - y), Prod.ext rfl hx.symm⟩⟩
    rw [hmaxX'.1, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp (hprodB_inj (hmem.trans (map_zero prodB).symm))
  refine ⟨hJ, hB₁, hB₂, hJ_inj, hcomp₁, hcomp₂, hB₁_inj, hB₂_inj, ?_⟩
  intro Q _ _ g q₁ q₂ hg hq₁ hq₂ hcq₁ hcq₂
  let prodQ : Q →ₗ[R] (P₁.Mod × P₂.Mod) := q₁.prod q₂
  let X'' := LinearMap.range prodQ
  have hle_X'' : X' ≤ X'' := by
    rw [← hprodB_range]
    rintro _ ⟨x, rfl⟩
    refine ⟨g x, Prod.ext ?_ ?_⟩
    · change (q₁.comp g) x = _; rw [hcq₁]; rfl
    · change (q₂.comp g) x = _; rw [hcq₂]; rfl
  have hX''Y : X'' ⊓ LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨q, rfl⟩, ⟨m₁, hm₁⟩⟩
    have hq2 : q₂ q = 0 := (congrArg Prod.snd hm₁).symm
    have hq0 : q = 0 := hq₂ (hq2.trans (map_zero q₂).symm)
    rw [hq0, map_zero]; exact Submodule.zero_mem _
  have hX''Z : X'' ⊓ LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨q, rfl⟩, ⟨m₂, hm₂⟩⟩
    have hq1 : q₁ q = 0 := (congrArg Prod.fst hm₂).symm
    have hq0 : q = 0 := hq₁ (hq1.trans (map_zero q₁).symm)
    rw [hq0, map_zero]; exact Submodule.zero_mem _
  have hX''_eq : X'' = X' := hmaxX'.2.2 X'' hle_X'' hX''Y hX''Z
  intro q
  have hmem : prodQ q ∈ LinearMap.range prodB := by
    rw [hprodB_range, ← hX''_eq]; exact ⟨q, rfl⟩
  rcases hmem with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply hq₁
  have h1 := congrArg Prod.fst hk
  change matrixInducedMap P_K P₁ B₁ hB₁ k = q₁ q at h1
  rw [← hcq₁] at h1
  exact h1

private lemma part2_algorithm {R : Type} [CommRing R] [IsNoetherianRing R]
    (ops : EffectiveNoetherian R) (P_N P₁ P₂ : FinPresentation R)
    (A₁ : Matrix (Fin P₁.numGens) (Fin P_N.numGens) R)
    (A₂ : Matrix (Fin P₂.numGens) (Fin P_N.numGens) R)
    (hA₁ : MatrixValid P_N P₁ A₁) (hA₂ : MatrixValid P_N P₂ A₂)
    (hι₁ : Function.Injective (matrixInducedMap P_N P₁ A₁ hA₁))
    (hι₂ : Function.Injective (matrixInducedMap P_N P₂ A₂ hA₂)) :
    ∃ steps : ℕ,
      ExtraProducesMaximal ops P_N P₁ P₂ A₁ A₂ hA₁ hA₂
        (iterateExtra ops P_N P₁ P₂ A₁ A₂ steps []) := by
  have hinit_map :
      (Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ [] ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) =
      LinearMap.range ((matrixInducedMap P_N P₁ A₁ hA₁).prod (matrixInducedMap P_N P₂ A₂ hA₂)) := by
    have hsp : Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ [] ++ ambientRels P₁ P₂} =
        Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂)} ⊔
          Submodule.span R {v | v ∈ ambientRels P₁ P₂} := by
      rw [← Submodule.span_union]; congr 1; ext v; simp
    have hmap_ker : (LinearMap.ker (ambientMap P₁ P₂)).map (ambientMap P₁ P₂) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨z, hz, rfl⟩
      rw [LinearMap.mem_ker.mp hz]
      exact Submodule.zero_mem _
    rw [hsp, Submodule.map_sup, ← ambientMap_ker, hmap_ker, sup_bot_eq,
      map_graphVecs A₁ A₂ hA₁ hA₂]
  have hXY₀ :
      (Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ [] ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inl R P₁.Mod P₂.Mod) = ⊥ := by
    rw [hinit_map, eq_bot_iff]
    rintro y ⟨⟨n, rfl⟩, ⟨m₁, hm₁⟩⟩
    have h2 : matrixInducedMap P_N P₂ A₂ hA₂ n = 0 := (congrArg Prod.snd hm₁).symm
    have hn : n = 0 := hι₂ (h2.trans (map_zero _).symm)
    rw [hn, map_zero]; exact Submodule.zero_mem _
  have hXZ₀ :
      (Submodule.span R {v | v ∈ List.ofFn (graphVecs A₁ A₂) ++ [] ++ ambientRels P₁ P₂}).map
        (ambientMap P₁ P₂) ⊓ LinearMap.range (LinearMap.inr R P₁.Mod P₂.Mod) = ⊥ := by
    rw [hinit_map, eq_bot_iff]
    rintro y ⟨⟨n, rfl⟩, ⟨m₂, hm₂⟩⟩
    have h1 : matrixInducedMap P_N P₁ A₁ hA₁ n = 0 := (congrArg Prod.fst hm₂).symm
    have hn : n = 0 := hι₁ (h1.trans (map_zero _).symm)
    rw [hn, map_zero]; exact Submodule.zero_mem _
  obtain ⟨steps, hnone, hXY, hXZ⟩ := iterateExtra_terminates ops P_N P₁ P₂ A₁ A₂ [] hXY₀ hXZ₀
  exact ⟨steps, presentation_correct ops P_N P₁ P₂ A₁ A₂ hA₁ hA₂ hι₁ _ hnone hXY hXZ⟩

/-! ### Section 3: Counterexample to the Edit's Quotient Reduction (Part 4) -/

private lemma part4_counterexample :
    ∃ (N M₁ M₂ : Type) (_ : AddCommGroup N) (_ : Module (Polynomial ℚ) N)
      (_ : Module.Finite (Polynomial ℚ) N)
      (_ : AddCommGroup M₁) (_ : Module (Polynomial ℚ) M₁)
      (_ : Module.Finite (Polynomial ℚ) M₁)
      (_ : AddCommGroup M₂) (_ : Module (Polynomial ℚ) M₂)
      (_ : Module.Finite (Polynomial ℚ) M₂)
      (ι₁ : N →ₗ[Polynomial ℚ] M₁) (ι₂ : N →ₗ[Polynomial ℚ] M₂),
      Nontrivial (M₁ ⧸ LinearMap.range ι₁) ∧
      Nonempty ((M₁ ⧸ LinearMap.range ι₁) ≃ₗ[Polynomial ℚ] (M₂ ⧸ LinearMap.range ι₂)) ∧
      IsMaximalCommonSubmodule ι₁ ι₂ := by
  let R := Polynomial ℚ
  let I : Ideal R := Ideal.span {Polynomial.X}
  let N : Type := I
  let M₁ : Type := R
  let M₂ : Type := N × (R ⧸ I)
  let ι₁ : N →ₗ[R] M₁ := Submodule.subtype I
  let ι₂ : N →ₗ[R] M₂ := LinearMap.inl R N (R ⧸ I)
  have : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  have : Module.Finite R M₁ := inferInstance
  have : Module.Finite R (R ⧸ I) := Module.Finite.quotient R I
  have : Module.Finite R M₂ := inferInstance
  refine ⟨N, M₁, M₂, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ι₁, ι₂, ?_, ?_, ?_⟩
  · have hrange₁ : LinearMap.range ι₁ = I := Submodule.range_subtype I
    have hnotmem : (1 : R) ∉ I := by
      intro h1
      rcases Ideal.mem_span_singleton.mp h1 with ⟨p, hp⟩
      have hev := congrArg (Polynomial.eval (0 : ℚ)) hp
      rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, zero_mul] at hev
      exact one_ne_zero hev
    refine ⟨⟨(LinearMap.range ι₁).mkQ 1, 0, ?_⟩⟩
    intro h0
    have : (1 : R) ∈ LinearMap.range ι₁ := (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [hrange₁] at this
    exact hnotmem this
  · have hrange₁ : LinearMap.range ι₁ = I := Submodule.range_subtype I
    have hker_snd : LinearMap.ker (LinearMap.snd R N (R ⧸ I)) = LinearMap.range ι₂ := by
      ext ⟨n, r⟩
      simp [ι₂, LinearMap.mem_ker, LinearMap.mem_range, eq_comm]
    let e₁ : (M₁ ⧸ LinearMap.range ι₁) ≃ₗ[R] (R ⧸ I) := Submodule.quotEquivOfEq _ _ hrange₁
    let e₂ : (M₂ ⧸ LinearMap.range ι₂) ≃ₗ[R] (R ⧸ I) :=
      (Submodule.quotEquivOfEq _ _ hker_snd.symm).trans
        (LinearMap.quotKerEquivOfSurjective (LinearMap.snd R N (R ⧸ I)) Prod.snd_surjective)
    exact ⟨e₁.trans e₂.symm⟩
  · refine ⟨Subtype.val_injective, fun a b h => congrArg Prod.fst h, ?_⟩
    intro Q _ _ g q₁ q₂ hg hq₁ hq₂ hcq₁ hcq₂ q
    let n : N := (q₂ q).1
    let rbar : R ⧸ I := (q₂ q).2
    let q' : Q := q - g n
    have hq₂q' : q₂ q' = (0, rbar) := by
      have hgn : q₂ (g n) = (n, 0) := by
        change (q₂.comp g) n = _; rw [hcq₂]; rfl
      rw [show q₂ q' = q₂ q - q₂ (g n) from map_sub q₂ q (g n), hgn]
      exact Prod.ext (sub_self n) (sub_zero rbar)
    have hXrbar : (Polynomial.X : R) • rbar = 0 := by
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective I rbar
      change I.mkQ p = rbar at hp
      rw [← hp, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_right p I (Ideal.subset_span rfl)
    have hq₂Xq' : q₂ ((Polynomial.X : R) • q') = 0 := by
      rw [map_smul, hq₂q']
      exact Prod.ext (smul_zero _) hXrbar
    have hXq' : (Polynomial.X : R) • q' = 0 := hq₂ (hq₂Xq'.trans (map_zero q₂).symm)
    have hXq₁ : (Polynomial.X : R) * q₁ q' = 0 := by
      have := congrArg q₁ hXq'
      rwa [map_smul, map_zero, smul_eq_mul] at this
    have hq₁0 : q₁ q' = 0 :=
      (mul_eq_zero.mp hXq₁).resolve_left Polynomial.X_ne_zero
    have hq'0 : q' = 0 := hq₁ (hq₁0.trans (map_zero q₁).symm)
    exact ⟨n, (sub_eq_zero.mp hq'0).symm⟩

end MO327592Proof

theorem OMA.solution : type_of% @OMA.S_mo_327592.main :=
  ⟨fun X' Y Z hXY hXZ => MO327592Proof.part1_theorem X' Y Z hXY hXZ,
   fun ops P_N P₁ P₂ A₁ A₂ hA₁ hA₂ hι₁ hι₂ =>
     MO327592Proof.part2_algorithm ops P_N P₁ P₂ A₁ A₂ hA₁ hA₂ hι₁ hι₂,
   fun _ _ _ => MvPolynomial.isNoetherianRing,
   MO327592Proof.part4_counterexample⟩
