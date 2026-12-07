import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1

namespace OneThirdTwoThirds

theorem solve : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1.H1 := by
  intro P _ _ _ E hE cases
  classical
  have efin : E.Finite :=
    ((Set.Finite.pi fun _ : P => Set.finite_Icc 1 (Nat.card P)).preimage DFunLike.coe_injective.injOn).subset
      fun f hf p _ => (hE f).1 hf ▸ Set.mem_range_self p
  have ene : E.Nonempty := by
    have : Finite (LinearExtension P) := ‹Finite P›
    let : Fintype (LinearExtension P) := Fintype.ofFinite _
    let e : Fin (Nat.card P) ≃o LinearExtension P :=
      Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card (α := LinearExtension P)).symm
    refine ⟨⟨fun p => (e.symm (toLinearExtension p)).val + 1, fun _ _ hab =>
      Nat.succ_le_succ (e.symm.monotone (toLinearExtension.monotone hab))⟩, (hE _).2 ?_⟩
    ext k
    refine ⟨fun ⟨p, hp⟩ => hp ▸ ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt (e.symm (toLinearExtension p)).isLt⟩,
      fun ⟨h1, h2⟩ => ⟨e ⟨k - 1, by omega⟩, by show (e.symm (e ⟨k - 1, _⟩)).val + 1 = k; rw [OrderIso.symm_apply_apply]; show k - 1 + 1 = k; omega⟩⟩
  have hn : 0 < E.ncard := (Set.ncard_pos efin).2 ene
  have einj {f : P →o ℕ} (hf : f ∈ E) : Function.Injective f := by
    have hc : (f '' Set.univ).ncard = (Set.univ : Set P).ncard := by
      rw [Set.image_univ, (hE f).1 hf, Set.ncard_univ, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    exact Set.injOn_univ.1 (Set.injOn_of_ncard_image_eq hc)
  have ratio {k : ℕ} (lo : E.ncard ≤ 3 * k) (hi : 3 * k ≤ 2 * E.ncard) : (k / E.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
    have hp : (0 : ℚ) < E.ncard := by exact_mod_cast hn
    exact ⟨(le_div_iff₀ hp).2 (by linarith [show (E.ncard : ℚ) ≤ 3 * k by exact_mod_cast lo]),
      (div_le_iff₀ hp).2 (by linarith [show (3 : ℚ) * k ≤ 2 * E.ncard by exact_mod_cast hi])⟩
  rcases cases with ⟨e, x0, moved⟩ | ⟨x, y, hxy, hswap⟩
  · let : Fintype P := Fintype.ofFinite P
    let : Fintype E := efin.fintype
    have : Nonempty E := ene.to_subtype
    let pc (a b : P) : ℕ := (Finset.univ.filter fun f : E => f.val a < f.val b).card
    have hpc (a b : P) : pc a b = {f ∈ E | f a < f b}.ncard := by
      rw [show pc a b = Fintype.card {f : E // f.val a < f.val b} from (Fintype.card_subtype _).symm,
        ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E) (fun f : P →o ℕ => f a < f b))
    have hcard : Fintype.card E = E.ncard := Set.fintypeCard_eq_ncard E
    by_contra noPair
    have hno (a b : P) : ¬(Fintype.card E ≤ 3 * pc a b ∧ 3 * pc a b ≤ 2 * Fintype.card E) := fun ⟨lo, hi⟩ =>
      noPair ⟨a, b, ratio (by rwa [← hpc, ← hcard]) (by rwa [← hpc, ← hcard])⟩
    let R (a b : P) : Prop := 2 * Fintype.card E < 3 * pc a b
    have hirr (a : P) : ¬ R a a := by simp [R, pc]
    have htot {a b : P} (hab : a ≠ b) : R a b ∨ R b a := by
      by_cases h : R a b; · exact .inl h
      right
      have hsum : pc a b + pc b a = Fintype.card E := by
        let A := Finset.univ.filter fun f : E => f.val a < f.val b
        let B := Finset.univ.filter fun f : E => f.val b < f.val a
        have hd : Disjoint A B := Finset.disjoint_left.2 fun _ hi hj =>
          not_lt_of_ge (le_of_lt (Finset.mem_filter.mp hj).2) (Finset.mem_filter.mp hi).2
        have hc : A ∪ B = Finset.univ := by
          ext f; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_gt_of_ne ((einj f.2).ne hab)
        change A.card + B.card = Finset.univ.card; rw [← Finset.card_union_of_disjoint hd, hc]
      have : ¬(Fintype.card E ≤ 3 * pc a b) := fun h1 => hno a b ⟨h1, Nat.le_of_not_gt h⟩
      dsimp [R]; omega
    have htr {a b c : P} (hab : R a b) (hbc : R b c) : R a c := by
      let A := Finset.univ.filter fun f : E => f.val a < f.val b
      let B := Finset.univ.filter fun f : E => f.val b < f.val c
      let C := Finset.univ.filter fun f : E => f.val a < f.val c
      have hi : (A ∩ B).card ≤ C.card := Finset.card_le_card fun i h => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2⟩
      have hu : (A ∪ B).card ≤ Fintype.card E := Finset.card_le_univ _
      have := Finset.card_inter_add_card_union A B
      have hpos : 0 < Fintype.card E := Fintype.card_pos
      have hA : 2 * Fintype.card E < 3 * A.card := hab
      have hB : 2 * Fintype.card E < 3 * B.card := hbc
      change 2 * Fintype.card E < 3 * C.card
      by_contra hnot; exact hno a c ⟨by change Fintype.card E ≤ 3 * C.card; omega, by change 3 * C.card ≤ 2 * Fintype.card E; omega⟩
    have hinv (a b : P) : R a b ↔ R (e a) (e b) := by
      dsimp [R]; rw [hpc, hpc]
      let r : E ≃ E :=
        { toFun := fun f => ⟨⟨fun z => f.1 (e.symm z), fun _ _ h => f.1.monotone (e.symm.monotone h)⟩,
            (hE _).2 (by change Set.range ((f.1 : P → ℕ) ∘ e.symm) = _; rw [e.symm.surjective.range_comp, (hE _).1 f.2])⟩
          invFun := fun f => ⟨⟨fun z => f.1 (e z), fun _ _ h => f.1.monotone (e.monotone h)⟩,
            (hE _).2 (by change Set.range ((f.1 : P → ℕ) ∘ e) = _; rw [e.surjective.range_comp, (hE _).1 f.2])⟩
          left_inv := fun f => Subtype.ext (by ext z; exact congrArg f.1 (e.symm_apply_apply z))
          right_inv := fun f => Subtype.ext (by ext z; exact congrArg f.1 (e.apply_symm_apply z)) }
      have heq : {f ∈ E | f a < f b}.ncard = {f ∈ E | f (e a) < f (e b)}.ncard := Set.ncard_congr' <|
        (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E) (fun f : P →o ℕ => f a < f b)).symm.trans <|
          (r.subtypeEquiv fun f => by change f.1 a < f.1 b ↔ f.1 (e.symm (e a)) < f.1 (e.symm (e b)); simp).trans <|
            Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ E) (fun f : P →o ℕ => f (e a) < f (e b))
      rw [heq]
    let pred (a : P) := Finset.univ.filter fun z => R z a
    have hinc {a b : P} (h : R a b) : (pred a).card < (pred b).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, htr (Finset.mem_filter.mp hz).2 h⟩).2
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun hx => hirr a (Finset.mem_filter.mp hx).2⟩)
    have hsame : (pred x0).card = (pred (e x0)).card := Finset.card_equiv e.toEquiv fun z => by
      simpa only [pred, Finset.mem_filter, Finset.mem_univ, true_and, OrderIso.coe_toEquiv] using hinv z x0
    rcases htot moved with h | h
    · exact (hinc h).ne hsame.symm
    · exact (hinc h).ne hsame
  · refine ⟨x, y, ?_⟩
    set S : Set (P →o ℕ) := {f ∈ E | Monotone (f ∘ Equiv.swap x y)}
    let flip (f : S) : P →o ℕ := ⟨f.1 ∘ Equiv.swap x y, f.2.2⟩
    have fmem (f : S) : flip f ∈ S :=
      ⟨(hE _).2 (by change Set.range ((f.1 : P → ℕ) ∘ Equiv.swap x y) = _; rw [(Equiv.swap x y).surjective.range_comp, (hE _).1 f.2.1]),
       by change Monotone (((f.1 : P → ℕ) ∘ Equiv.swap x y) ∘ Equiv.swap x y); intro a b h; simpa [Function.comp_apply] using f.1.monotone h⟩
    let ex : S ≃ S := ⟨fun f => ⟨flip f, fmem f⟩, fun f => ⟨flip f, fmem f⟩, fun f => by ext p; simp [flip], fun f => by ext p; simp [flip]⟩
    have hsym : {f ∈ S | f x < f y}.ncard = {f ∈ S | f y < f x}.ncard := Nat.card_congr <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (fun f : P →o ℕ => f x < f y)).symm.trans <|
        (ex.subtypeEquiv fun f => by simp [ex, flip]).trans <|
          Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (fun f : P →o ℕ => f y < f x)
    have hpart (U : Set (P →o ℕ)) (hu : U ⊆ E) : {f ∈ U | f x < f y}.ncard + {f ∈ U | f y < f x}.ncard = U.ncard := by
      have heq : {f ∈ U | f x < f y} ∪ {f ∈ U | f y < f x} = U := by
        ext f; exact ⟨fun h => h.elim And.left And.left, fun h => ((einj (hu h)).ne hxy).lt_or_gt.elim (fun hl => .inl ⟨h, hl⟩) (fun hg => .inr ⟨h, hg⟩)⟩
      exact (Set.ncard_union_eq (Set.disjoint_left.2 fun _ h k => not_lt_of_gt h.2 k.2)
        ((efin.subset hu).subset fun _ h => h.1) ((efin.subset hu).subset fun _ h => h.1)).symm.trans (congrArg Set.ncard heq)
    have hsub : S ⊆ E := fun _ h => h.1
    have hle (a b : P) : {f ∈ S | f a < f b}.ncard ≤ {f ∈ E | f a < f b}.ncard :=
      Set.ncard_le_ncard (fun _ h => ⟨hsub h.1, h.2⟩) (efin.subset fun _ h => h.1)
    have := hpart S hsub; have := hpart E subset_rfl; have := hle x y; have := hle y x
    exact ratio (by omega) (by omega)

end OneThirdTwoThirds

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1.H1 := OneThirdTwoThirds.solve
