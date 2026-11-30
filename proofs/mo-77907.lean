import OMAStatements.S_mo_77907

/-!
Proof of constructive multicolor Ramsey lower-bound conversion via lexicographic
powers, the inductive two-color Ramsey bucket bound for color regrouping, and
exact clique numbers for powers of the merged 16-vertex Greenwood-Gleason coloring.
-/

namespace MO77907Proof

open OMA.S_mo_77907 Finset

private lemma card_words {V : Type*} [Fintype V] :
    ∀ t : ℕ, Fintype.card (Words V t) = (Fintype.card V) ^ t
  | 0 => by
    change Fintype.card PUnit = (Fintype.card V) ^ 0
    simp [Fintype.card_unique]
  | t + 1 => by
    change Fintype.card (V × Words V t) = (Fintype.card V) ^ (t + 1)
    rw [Fintype.card_prod, card_words t, pow_succ']

private lemma regroup_symm {V C D : Type*} {f : V → V → C}
    (hf : ∀ x y, f x y = f y x) (g : C → D) :
    ∀ x y, regroup f g x y = regroup f g y x := by
  intro x y
  simp only [regroup, hf x y]

private lemma productColor_symm {V W C : Type*} [DecidableEq V]
    {f : V → V → C} {g : W → W → C}
    (hf : ∀ x y, f x y = f y x) (hg : ∀ x y, g x y = g y x) :
    ∀ x y : V × W, productColor f g x y = productColor f g y x := by
  intro x y
  simp only [productColor]
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, hg x.2 y.2]
  · rw [if_neg h, if_neg (Ne.symm h), hf x.1 y.1]

private lemma powerColor_symm {V C : Type*} [DecidableEq V]
    {f : V → V → C} (hf : ∀ x y, f x y = f y x) (d : C) :
    ∀ (t : ℕ) (x y : Words V t), powerColor f d t x y = powerColor f d t y x
  | 0, _, _ => rfl
  | t + 1, x, y => productColor_symm hf (powerColor_symm hf d t) x y

private lemma mono_empty {V C : Type*} (f : V → V → C) (c : C) : Mono f c ∅ := by
  intro x hx
  simp at hx

private lemma card_le_cliqueNumber {V C : Type*} [Fintype V]
    {f : V → V → C} {c : C} {S : Finset V} (hS : Mono f c S) :
    S.card ≤ cliqueNumber f c := by
  classical
  unfold cliqueNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

private lemma exists_mono_card_eq_cliqueNumber {V C : Type*} [Fintype V]
    (f : V → V → C) (c : C) :
    ∃ S : Finset V, Mono f c S ∧ S.card = cliqueNumber f c := by
  classical
  unfold cliqueNumber
  have hne : ((Finset.univ : Finset (Finset V)).filter (Mono f c)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, mono_empty f c⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hmax.symm⟩

private lemma cliqueNumber_le_iff {V C : Type*} [Fintype V]
    {f : V → V → C} {c : C} {m : ℕ} :
    cliqueNumber f c ≤ m ↔ ∀ S : Finset V, Mono f c S → S.card ≤ m := by
  classical
  unfold cliqueNumber
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS
    exact h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  · intro h S hS
    exact h S (Finset.mem_filter.mp hS).2

private lemma mono_productColor_product {V W C : Type*} [DecidableEq V]
    {f : V → V → C} {g : W → W → C} {c : C} {S : Finset V} {T : Finset W}
    (hS : Mono f c S) (hT : Mono g c T) :
    Mono (productColor f g) c (S ×ˢ T) := by
  intro p hp q hq hpq
  rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
  rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
  simp only [productColor]
  split_ifs with h1
  · have h2 : p.2 ≠ q.2 := fun h2' => hpq (Prod.ext h1 h2')
    exact hT p.2 hp2 q.2 hq2 h2
  · exact hS p.1 hp1 q.1 hq1 h1

private lemma cliqueNumber_productColor {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (f : V → V → C) (g : W → W → C) (c : C) :
    cliqueNumber (productColor f g) c = cliqueNumber f c * cliqueNumber g c := by
  classical
  apply le_antisymm
  · rw [cliqueNumber_le_iff]
    intro U hU
    let S : Finset V := U.image Prod.fst
    have hS_mono : Mono f c S := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨p, hpU, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, hqU, rfl⟩
      have hpq : p ≠ q := fun heq => hxy (congrArg Prod.fst heq)
      have hcol := hU p hpU q hqU hpq
      simp only [productColor, if_neg hxy] at hcol
      exact hcol
    have hS_le : S.card ≤ cliqueNumber f c := card_le_cliqueNumber hS_mono
    have hfib : U.card = ∑ a ∈ S, (U.filter (fun p => p.1 = a)).card := by
      simpa [S] using Finset.card_eq_sum_card_fiberwise
        (s := U) (t := S) (f := Prod.fst) (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
    have hfib_le : ∀ a ∈ S, (U.filter (fun p => p.1 = a)).card ≤ cliqueNumber g c := by
      intro a _
      let Fa := U.filter (fun p => p.1 = a)
      let Ta := Fa.image Prod.snd
      have hcard_eq : Fa.card = Ta.card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro p hp q hq hpq
        have hp1 : p.1 = a := (Finset.mem_filter.mp hp).2
        have hq1 : q.1 = a := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hp1.trans hq1.symm) hpq
      have hTa_mono : Mono g c Ta := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨p, hpF, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨q, hqF, rfl⟩
        have hpU : p ∈ U := (Finset.mem_filter.mp hpF).1
        have hp1 : p.1 = a := (Finset.mem_filter.mp hpF).2
        have hqU : q ∈ U := (Finset.mem_filter.mp hqF).1
        have hq1 : q.1 = a := (Finset.mem_filter.mp hqF).2
        have hpq : p ≠ q := fun heq => huv (congrArg Prod.snd heq)
        have hcol := hU p hpU q hqU hpq
        simp only [productColor, hp1, hq1, ↓reduceIte] at hcol
        exact hcol
      rw [hcard_eq]
      exact card_le_cliqueNumber hTa_mono
    calc
      U.card = ∑ a ∈ S, (U.filter (fun p => p.1 = a)).card := hfib
      _ ≤ ∑ _a ∈ S, cliqueNumber g c := Finset.sum_le_sum hfib_le
      _ = S.card * cliqueNumber g c := by simp
      _ ≤ cliqueNumber f c * cliqueNumber g c := Nat.mul_le_mul_right _ hS_le
  · obtain ⟨S, hS, hScard⟩ := exists_mono_card_eq_cliqueNumber f c
    obtain ⟨T, hT, hTcard⟩ := exists_mono_card_eq_cliqueNumber g c
    have hST := card_le_cliqueNumber (mono_productColor_product hS hT)
    rw [Finset.card_product, hScard, hTcard] at hST
    exact hST

private lemma cliqueNumber_punit {C : Type*} (d c : C) :
    cliqueNumber (fun _ _ : PUnit => d) c = 1 := by
  apply le_antisymm
  · rw [cliqueNumber_le_iff]
    intro S _
    simpa using Finset.card_le_univ S
  · have hmono : Mono (fun _ _ : PUnit => d) c ({PUnit.unit} : Finset PUnit) := by
      intro x _ y _ hxy
      exact absurd (Subsingleton.elim x y) hxy
    simpa using card_le_cliqueNumber hmono

private lemma cliqueNumber_powerColor {V C : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → C) (d : C) (c : C) :
    ∀ t : ℕ, cliqueNumber (powerColor f d t) c = (cliqueNumber f c) ^ t
  | 0 => by
    change cliqueNumber (fun _ _ : PUnit => d) c = (cliqueNumber f c) ^ 0
    rw [cliqueNumber_punit, pow_zero]
  | t + 1 => by
    change cliqueNumber (productColor f (powerColor f d t)) c = (cliqueNumber f c) ^ (t + 1)
    rw [cliqueNumber_productColor, cliqueNumber_powerColor f d c t, pow_succ']

private lemma pairwiseOn_subset {V : Type*} {P : V → V → Prop} {S T : Finset V}
    (hTS : T ⊆ S) (hS : PairwiseOn P S) : PairwiseOn P T :=
  fun x hx y hy hxy => hS x (hTS hx) y (hTS hy) hxy

private lemma card_le_two {V : Type*} [DecidableEq V]
    (R B : V → V → Prop) (hR : ∀ x y, R x y → R y x) (hB : ∀ x y, B x y → B y x)
    (a b : ℕ) (S : Finset V)
    (hRB : PairwiseOn (fun x y => R x y ∨ B x y) S)
    (ha : ∀ T ⊆ S, PairwiseOn R T → T.card ≤ a)
    (hb : ∀ T ⊆ S, PairwiseOn B T → T.card ≤ b) :
    S.card ≤ two a b := by
  cases a with
  | zero =>
    rw [two]
    by_contra hne
    have hpos : 0 < S.card := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have h1 := ha {v} (Finset.singleton_subset_iff.mpr hv) (fun x hx y hy hxy => by
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy)
    simp at h1
  | succ a =>
    cases b with
    | zero =>
      rw [two]
      by_contra hne
      have hpos : 0 < S.card := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have h1 := hb {v} (Finset.singleton_subset_iff.mpr hv) (fun x hx y hy hxy => by
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy)
      simp at h1
    | succ b =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hvS⟩
      · simp
      · let _ := Classical.decPred (R v)
        let S' := S.erase v
        let SR := S'.filter (fun y => R v y)
        let SB := S'.filter (fun y => ¬ R v y)
        have hS'_sub : S' ⊆ S := Finset.erase_subset v S
        have hSR_sub : SR ⊆ S := (Finset.filter_subset _ _).trans hS'_sub
        have hSB_sub : SB ⊆ S := (Finset.filter_subset _ _).trans hS'_sub
        have hR_le : SR.card ≤ two a (b + 1) := by
          refine card_le_two R B hR hB a (b + 1) SR
            (pairwiseOn_subset hSR_sub hRB) ?_ ?_
          · intro T hTSR hTR
            have hvT : v ∉ T := fun hv_in =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hTSR hv_in)).1).1 rfl
            have hins_sub : insert v T ⊆ S := Finset.insert_subset hvS (hTSR.trans hSR_sub)
            have hins_R : PairwiseOn R (insert v T) := by
              intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with hxv | hxT <;>
                rcases Finset.mem_insert.mp hy with hyv | hyT
              · exact absurd (hxv.trans hyv.symm) hxy
              · rw [hxv]
                exact (Finset.mem_filter.mp (hTSR hyT)).2
              · rw [hyv]
                exact hR _ _ (Finset.mem_filter.mp (hTSR hxT)).2
              · exact hTR x hxT y hyT hxy
            have hcard := ha (insert v T) hins_sub hins_R
            rw [Finset.card_insert_of_notMem hvT] at hcard
            omega
          · intro T hTSR hTB
            exact hb T (hTSR.trans hSR_sub) hTB
        have hB_le : SB.card ≤ two (a + 1) b := by
          refine card_le_two R B hR hB (a + 1) b SB
            (pairwiseOn_subset hSB_sub hRB) ?_ ?_
          · intro T hTSB hTR
            exact ha T (hTSB.trans hSB_sub) hTR
          · intro T hTSB hTB
            have hvT : v ∉ T := fun hv_in =>
              (Finset.mem_erase.mp (Finset.mem_filter.mp (hTSB hv_in)).1).1 rfl
            have hins_sub : insert v T ⊆ S := Finset.insert_subset hvS (hTSB.trans hSB_sub)
            have hins_B : PairwiseOn B (insert v T) := by
              intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with hxv | hxT <;>
                rcases Finset.mem_insert.mp hy with hyv | hyT
              · exact absurd (hxv.trans hyv.symm) hxy
              · rw [hxv]
                have hySB := Finset.mem_filter.mp (hTSB hyT)
                have hyS : y ∈ S := hS'_sub hySB.1
                have hvy : v ≠ y := (Finset.mem_erase.mp hySB.1).1.symm
                rcases hRB v hvS y hyS hvy with hRv | hBv
                · exact absurd hRv hySB.2
                · exact hBv
              · rw [hyv]
                have hxSB := Finset.mem_filter.mp (hTSB hxT)
                have hxS : x ∈ S := hS'_sub hxSB.1
                have hxv : v ≠ x := (Finset.mem_erase.mp hxSB.1).1.symm
                rcases hRB v hvS x hxS hxv with hRv | hBv
                · exact absurd hRv hxSB.2
                · exact hB _ _ hBv
              · exact hTB x hxT y hyT hxy
            have hcard := hb (insert v T) hins_sub hins_B
            rw [Finset.card_insert_of_notMem hvT] at hcard
            omega
        have hsplit : SR.card + SB.card = S'.card :=
          Finset.card_filter_add_card_filter_not (s := S') (p := fun y => R v y)
        have hScard : S.card = 1 + S'.card := by
          rw [add_comm]
          exact (Finset.card_erase_add_one hvS).symm
        calc
          S.card = 1 + S'.card := hScard
          _ = 1 + (SR.card + SB.card) := by rw [hsplit]
          _ ≤ 1 + (two a (b + 1) + two (a + 1) b) := Nat.add_le_add_left (Nat.add_le_add hR_le hB_le) 1
          _ = two (a + 1) (b + 1) := by rw [two, add_assoc]
termination_by a + b

private lemma card_le_bucketBound {V C : Type*} [DecidableEq V] [DecidableEq C]
    (f : V → V → C) (hf : ∀ x y, f x y = f y x) (s : ℕ)
    (hs : ∀ c T, Mono f c T → T.card ≤ s) :
    ∀ (K : Finset C) (S : Finset V),
      PairwiseOn (fun x y => f x y ∈ K) S → S.card ≤ bucketBound K.card s := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro S hS
    rw [Finset.card_empty, bucketBound]
    by_contra hlt
    have h1lt : 1 < S.card := Nat.lt_of_not_le hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
    exact Finset.notMem_empty _ (hS x hx y hy hxy)
  | @insert c₀ K' hc₀ ih =>
    intro S hS
    rw [Finset.card_insert_of_notMem hc₀, bucketBound]
    refine card_le_two (fun x y => f x y = c₀) (fun x y => f x y ∈ K')
      (fun x y h => by rw [hf x y] at h; exact h)
      (fun x y h => by rw [hf x y] at h; exact h)
      s (bucketBound K'.card s) S ?_ ?_ ?_
    · intro x hx y hy hxy
      exact Finset.mem_insert.mp (hS x hx y hy hxy)
    · intro T _ hTR
      exact hs c₀ T hTR
    · intro T _ hTB
      exact ih T hTB

private lemma cliqueNumber_regroup_le_bucketBound {V C D : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [DecidableEq D] {s : ℕ}
    (f : V → V → C) (hf : ∀ x y, f x y = f y x)
    (hs : ∀ c T, Mono f c T → T.card ≤ s) (g : C → D) (c : D) :
    cliqueNumber (regroup f g) c ≤
      bucketBound (Finset.univ.filter (fun j => g j = c)).card s := by
  rw [cliqueNumber_le_iff]
  intro S hS
  refine card_le_bucketBound f hf s hs (Finset.univ.filter (fun j => g j = c)) S ?_
  intro x hx y hy hxy
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hS x hx y hy hxy⟩

private def baseColor (e : ℕ) : Fin 3 :=
  if e ∈ ([1, 2, 4, 8, 15] : List ℕ) then 0 else
  if e ∈ ([3, 5, 7, 10, 11] : List ℕ) then 1 else 2

private lemma baseColor_no_triangle :
    ∀ a b : Fin 16, a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
      ¬ (baseColor a.val = baseColor b.val ∧
        baseColor a.val = baseColor (a.val ^^^ b.val)) := by
  decide

private lemma base_symm : ∀ x y : Fin 16, base x y = base y x := by
  intro x y
  simp only [base, Nat.xor_comm x.val y.val]

private lemma base_eq_baseColor (x y : Fin 16) : base x y = baseColor (x.val ^^^ y.val) := rfl

private lemma base_mono_card_le_two : ∀ (c : Fin 3) (T : Finset (Fin 16)), Mono base c T → T.card ≤ 2 := by
  intro c T hT
  by_contra hlt
  have h2lt : 2 < T.card := Nat.lt_of_not_le hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  have hlt16_a : x.val ^^^ y.val < 16 :=
    Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt
  have hlt16_b : y.val ^^^ z.val < 16 :=
    Nat.xor_lt_two_pow (n := 4) y.isLt z.isLt
  let a : Fin 16 := ⟨x.val ^^^ y.val, hlt16_a⟩
  let b : Fin 16 := ⟨y.val ^^^ z.val, hlt16_b⟩
  have ha0 : a.val ≠ 0 := by
    intro h0
    apply hxy
    have h := congrArg (· ^^^ y.val) h0
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h
    exact Fin.ext h
  have hb0 : b.val ≠ 0 := by
    intro h0
    apply hyz
    have h := congrArg (· ^^^ z.val) h0
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h
    exact Fin.ext h
  have hab : a ≠ b := by
    intro heq
    have hval : x.val ^^^ y.val = y.val ^^^ z.val := congrArg Fin.val heq
    have hcancel : (x.val ^^^ y.val) ^^^ y.val = (y.val ^^^ z.val) ^^^ y.val := by rw [hval]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hcancel
    rw [Nat.xor_comm y.val z.val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hcancel
    exact hxz (Fin.ext hcancel)
  have hxor : a.val ^^^ b.val = x.val ^^^ z.val := by
    change (x.val ^^^ y.val) ^^^ (y.val ^^^ z.val) = x.val ^^^ z.val
    rw [Nat.xor_assoc, ← Nat.xor_assoc y.val y.val z.val, Nat.xor_self, Nat.zero_xor]
  have hc1 : baseColor a.val = c := by
    rw [← base_eq_baseColor]
    exact hT x hx y hy hxy
  have hc2 : baseColor b.val = c := by
    rw [← base_eq_baseColor]
    exact hT y hy z hz hyz
  have hc3 : baseColor (a.val ^^^ b.val) = c := by
    rw [hxor, ← base_eq_baseColor]
    exact hT x hx z hz hxz
  exact baseColor_no_triangle a b ha0 hb0 hab ⟨hc1.trans hc2.symm, hc1.trans hc3.symm⟩

private lemma cliqueNumber_merged_false : cliqueNumber merged false = 2 := by
  apply le_antisymm
  · rw [cliqueNumber_le_iff]
    intro T hT
    refine base_mono_card_le_two 0 T ?_
    intro x hx y hy hxy
    have hcol := hT x hx y hy hxy
    simpa [merged, regroup, merge] using hcol
  · have hmono : Mono merged false ({0, 1} : Finset (Fin 16)) := by
      dsimp [Mono, PairwiseOn]
      decide
    have hle := card_le_cliqueNumber hmono
    have hcard : ({0, 1} : Finset (Fin 16)).card = 2 := by decide
    rw [hcard] at hle
    exact hle

private lemma cliqueNumber_merged_true : cliqueNumber merged true = 5 := by
  apply le_antisymm
  · have hle := cliqueNumber_regroup_le_bucketBound base base_symm base_mono_card_le_two merge true
    have hcard : (Finset.univ.filter (fun j : Fin 3 => merge j = true)).card = 2 := by decide
    rw [hcard] at hle
    simpa [merged, bucketBound, two] using hle
  · have hmono : Mono merged true ({0, 3, 5, 9, 14} : Finset (Fin 16)) := by
      dsimp [Mono, PairwiseOn]
      decide
    have hle := card_le_cliqueNumber hmono
    have hcard : ({0, 3, 5, 9, 14} : Finset (Fin 16)).card = 5 := by decide
    rw [hcard] at hle
    exact hle

end MO77907Proof

theorem OMA.solution : type_of% @OMA.S_mo_77907.main := by
  open OMA.S_mo_77907 in
  refine ⟨?_, MO77907Proof.base_mono_card_le_two, ?_⟩
  · intro r k₁ k₂ s f hf hs g d t
    refine ⟨?_, ?_, ?_⟩
    · simpa using MO77907Proof.card_words (V := Fin r) t
    · exact MO77907Proof.powerColor_symm (MO77907Proof.regroup_symm hf g) d t
    · intro c
      refine ⟨MO77907Proof.cliqueNumber_powerColor (regroup f g) d c t, ?_⟩
      rw [MO77907Proof.cliqueNumber_powerColor (regroup f g) d c t]
      exact Nat.pow_le_pow_left
        (MO77907Proof.cliqueNumber_regroup_le_bucketBound f hf hs g c) t
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using MO77907Proof.card_words (V := Fin 16) t
    · exact MO77907Proof.powerColor_symm
        (MO77907Proof.regroup_symm MO77907Proof.base_symm merge) false t
    · rw [MO77907Proof.cliqueNumber_powerColor merged false false t,
        MO77907Proof.cliqueNumber_merged_false]
    · rw [MO77907Proof.cliqueNumber_powerColor merged false true t,
        MO77907Proof.cliqueNumber_merged_true]
