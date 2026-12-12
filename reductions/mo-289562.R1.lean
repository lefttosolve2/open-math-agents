import OMAStatements.S_mo_289562
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Order.PiLex

-- Credit: @para1lel

namespace OMA.R_mo_289562_R1

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_289562

private lemma head_le_of_lex {n : ℕ} {x y : Fin (n + 1) → ℕ}
    (h : Pi.Lex (· < ·) (· < ·) x y) : x 0 ≤ y 0 := by
  obtain ⟨i, he, hi⟩ := h
  refine Fin.cases ?_ (fun j => ?_) i he hi
  · exact fun _ hlt => hlt.le
  · intro hEq _
    exact (hEq 0 (by change 0 < j.val + 1; omega)).le

private lemma tail_lt_of_lex_of_head_eq {n : ℕ} {x y : Fin (n + 1) → ℕ}
    (h : Pi.Lex (· < ·) (· < ·) x y) (hh : x 0 = y 0) :
    Pi.Lex (· < ·) (· < ·) (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
  obtain ⟨i, he, hi⟩ := h
  refine Fin.cases ?_ (fun j => ?_) i he hi
  · exact fun _ hlt => (hlt.ne hh).elim
  · intro hEq hlt
    exact ⟨j, fun k hk => hEq k.succ (Fin.succ_lt_succ_iff.mpr hk), hlt⟩

private lemma nat_eventually_constant {f : ℕ → ℕ} (hf : Monotone f)
    {b : ℕ} (hb : ∀ i, f i ≤ b) : ∃ N, ∀ i, N ≤ i → f (i + 1) = f i := by
  classical
  have hex : ∃ d, ∃ i, b - f i = d := ⟨b - f 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨N, fun i hi => ?_⟩
  have hmin := Nat.find_min' hex (show ∃ j, b - f j = b - f (i + 1) from ⟨i + 1, rfl⟩)
  rw [← hN] at hmin
  have h₁ : f N ≤ f i := hf hi
  have h₂ : f i ≤ f (i + 1) := hf (Nat.le_succ i)
  have h₃ : f (i + 1) ≤ b := hb (i + 1)
  omega

private lemma lex_rank_head_antitone {L : Type} [PartialOrder L] {n : ℕ}
    {S : Set L} {rank : L → Fin (n + 1) → ℕ}
    (hstrict : ∀ {x y}, x ∈ S → y ∈ S → x < y → Pi.Lex (· < ·) (· < ·) (rank y) (rank x))
    {x y : L} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : rank y 0 ≤ rank x 0 := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact head_le_of_lex (hstrict hx hy hlt)

private lemma dev_of_lex_rank {L : Type} [PartialOrder L] (n : ℕ)
    (S : Set L) (lo : L) (hlo : lo ∈ S) (hbound : ∀ x ∈ S, lo ≤ x)
    (rank : L → Fin (n + 1) → ℕ)
    (hstrict : ∀ {x y}, x ∈ S → y ∈ S → x < y → Pi.Lex (· < ·) (· < ·) (rank y) (rank x)) :
    HasKrullDevLe n S := by
  induction n generalizing S lo with
  | zero =>
    let hhead := @lex_rank_head_antitone L _ 0 S rank hstrict
    intro a ha hdown
    have hmono := monotone_nat_of_le_succ fun i => hhead (ha (i + 1)) (ha i) (hdown i)
    obtain ⟨N, hN⟩ := nat_eventually_constant hmono (fun i => hhead hlo (ha i) (hbound _ (ha i)))
    refine ⟨N, fun i hi => ?_⟩
    by_contra hne
    obtain ⟨j, _, hj⟩ := hstrict (ha (i + 1)) (ha i) (lt_of_le_of_ne (hdown i) hne)
    rw [Fin.eq_zero j] at hj
    exact hj.ne (hN i hi).symm
  | succ n ih =>
    let hhead := @lex_rank_head_antitone L _ (n + 1) S rank hstrict
    intro a ha hdown
    have hmono := monotone_nat_of_le_succ fun i => hhead (ha (i + 1)) (ha i) (hdown i)
    obtain ⟨N, hN⟩ := nat_eventually_constant hmono (fun i => hhead hlo (ha i) (hbound _ (ha i)))
    refine ⟨N, fun i hi => ?_⟩
    have heq {x : L} (hx : x ∈ S) (hl : a (i + 1) ≤ x) (hu : x ≤ a i) :
        rank x 0 = rank (a i) 0 :=
      le_antisymm ((hhead (ha (i + 1)) hx hl).trans_eq (hN i hi)) (hhead hx (ha i) hu)
    refine ih {x ∈ S | a (i + 1) ≤ x ∧ x ≤ a i} (a (i + 1))
      ⟨ha (i + 1), le_rfl, hdown i⟩ (fun _ hx => hx.2.1) (fun x j => rank x j.succ) ?_
    intro x y hx hy hxy
    exact tail_lt_of_lex_of_head_eq (hstrict hx.1 hy.1 hxy)
      ((heq hy.1 hy.2.1 hy.2.2).trans (heq hx.1 hx.2.1 hx.2.2).symm)

private lemma injective_of_cyclic_ext_one {R : Type} [Ring R]
    [HasExt.{0} (ModuleCat.{0} R)] (Y : ModuleCat.{0} R)
    (h : ∀ I : Ideal R, Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) Y 1)) : Injective Y := by
  apply (Module.injective_iff_injective_object R Y).mp
  apply Module.Baer.injective
  intro I f
  let A := ModuleCat.of R I
  let B := ModuleCat.of R R
  let Q := ModuleCat.of R (R ⧸ I)
  let i : A ⟶ B := ModuleCat.ofHom I.subtype
  let p : B ⟶ Q := ModuleCat.ofHom I.mkQ
  let C := ShortComplex.moduleCatMkOfKerLERange i p (by
    change I.subtype.range ≤ I.mkQ.ker
    rw [Submodule.ker_mkQ, Submodule.range_subtype])
  have hC : C.ShortExact := by
    refine
      { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker C).mpr ?_
        mono_f := (ModuleCat.mono_iff_injective C.f).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective C.g).mpr I.mkQ_surjective }
    change I.subtype.range = I.mkQ.ker
    rw [Submodule.ker_mkQ, Submodule.range_subtype]
  let : Subsingleton (Ext.{0} C.X₃ Y 1) := h I
  let ff : C.X₁ ⟶ Y := ModuleCat.ofHom f
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hC Y (Ext.mk₀ ff)
    (zero_add 1) (Subsingleton.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective C.X₂ Y).surjective e
  have hg : C.f ≫ g = ff := (Ext.mk₀_bijective C.X₁ Y).injective
    ((Ext.mk₀_comp_mk₀ C.f g).symm.trans he)
  exact ⟨g.hom, fun x hx => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) ⟨x, hx⟩⟩

private lemma ext_zero_of_cyclic_ext_zero {R : Type} [Ring R]
    [HasExt.{0} (ModuleCat.{0} R)] (n : ℕ) (Y : ModuleCat.{0} R)
    (h : ∀ I : Ideal R, Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) Y (n + 1)))
    (X : ModuleCat.{0} R) (e : Ext.{0} X Y (n + 1)) : e = 0 := by
  induction n generalizing Y with
  | zero =>
    let : Injective Y := injective_of_cyclic_ext_one Y h
    exact e.eq_zero_of_injective
  | succ n ih =>
    let P := (EnoughInjectives.presentation Y).some
    let C := ShortComplex.mk P.f (cokernel.π P.f) (cokernel.condition P.f)
    have hC : C.ShortExact :=
      { exact := ShortComplex.exact_cokernel P.f
        mono_f := P.mono
        epi_g := inferInstanceAs (Epi (cokernel.π P.f)) }
    let : Injective C.X₂ := P.injective
    have hQ (I : Ideal R) : Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) C.X₃ (n + 1)) := by
      let : Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) C.X₁ (n + 1 + 1)) := h I
      apply subsingleton_of_forall_eq 0
      intro a
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ _ hC a (rfl : n + 1 + 1 = n + 1 + 1)
        (Subsingleton.elim _ _)
      exact hb.symm.trans (by rw [b.eq_zero_of_injective, Ext.zero_comp])
    have hz : e.comp (Ext.mk₀ C.f) (add_zero (n + 1 + 1)) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ X hC e hz (rfl : n + 1 + 1 = n + 1 + 1)
    exact ha.symm.trans (by rw [ih C.X₃ hQ a, Ext.zero_comp])

private lemma ext_zero_of_proj_bound {R : Type} [Ring R] {X Y : ModuleCat.{0} R}
    {n j : ℕ} (hb : projDim R X ≤ (n : ℕ∞)) (hj : n < j) :
    letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    Subsingleton (Ext.{0} X Y j) := by
  by_contra he
  have hn := not_subsingleton_iff_nontrivial.mp he
  have hle : (j : ℕ∞) ≤ projDim R X :=
    le_iSup_of_le Y (le_iSup_of_le j (le_iSup (fun _ => (j : ℕ∞)) hn))
  exact (not_le_of_gt hj) (ENat.natCast_le_natCast.mp (hle.trans hb))

/-- A finite global-dimension bound gives an order-reversing lexicographic rank
on left ideals with one natural-number coordinate per allowed deviation level. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    leftGlobalDim R ≤ (n : ℕ∞) →
      ∃ rank : Submodule R R → Fin (n + 1) → ℕ,
        ∀ {I J}, I < J → Pi.Lex (· < ·) (· < ·) (rank J) (rank I)

/-- Any uniform bound for projective dimensions of simple modules also bounds
those of all cyclic modules over a two-sided Noetherian ring. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ I : Ideal R, projDim R (ModuleCat.of R (R ⧸ I)) ≤ (n : ℕ∞)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_289562.main := by
  intro h₁ h₂
  constructor
  · intro R _ _ _ n hn
    obtain ⟨rank, hRank⟩ := h₁ R n hn
    exact dev_of_lex_rank n Set.univ ⊥ (Set.mem_univ _) (fun _ _ => bot_le) rank
      (fun _ _ h => hRank h)
  · intro R _ _ _
    let d : ℕ∞ := ⨆ (S : Type) (_ : AddCommGroup S) (_ : Module R S) (_ : IsSimpleModule R S),
      projDim R (ModuleCat.of R S)
    change leftGlobalDim R = d
    apply le_antisymm
    · by_cases hd : d = ⊤
      · rw [hd]; exact le_top
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hd
        have hsimple (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
            projDim R (ModuleCat.of R S) ≤ (n : ℕ∞) := by
          rw [hn]
          apply le_iSup_of_le S
          apply le_iSup_of_le ‹AddCommGroup S›
          apply le_iSup_of_le ‹Module R S›
          exact le_iSup (fun _ : IsSimpleModule R S => projDim R (ModuleCat.of R S)) inferInstance
        let : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        rw [← hn]
        unfold leftGlobalDim projDim
        refine iSup_le fun X => iSup_le fun Y => iSup_le fun j => iSup_le fun h => ?_
        apply ENat.natCast_le_natCast.mpr
        by_contra hj
        have hnj : n < j := Nat.lt_of_not_ge hj
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        have hcyc (I : Ideal R) := ext_zero_of_proj_bound (Y := Y) (h₂ R n hsimple I) hnj
        exact (not_subsingleton_iff_nontrivial.mpr h) (subsingleton_of_forall_eq 0 fun e =>
          ext_zero_of_cyclic_ext_zero m Y hcyc X e)
    · exact iSup_le fun S => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        le_iSup (projDim R) (ModuleCat.of R S)

end OMA.R_mo_289562_R1
