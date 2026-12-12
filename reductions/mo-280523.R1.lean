import OMAStatements.S_mo_280523
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.RingTheory.Finiteness.Prod

-- Credit: @para1lel

namespace OMA.R_mo_280523_R1

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_280523

private lemma global_ext_zero {A : Type} [Ring A] [HasExt.{0} (ModuleCat.{0} A)]
    {d j : ℕ} (hd : leftGlobalDim A ≤ (d : ℕ∞)) (hj : d < j)
    {X Y : ModuleCat.{0} A} (e : Ext.{0} X Y j) : e = 0 := by
  by_contra he
  let h : Nontrivial (Ext.{0} X Y j) := ⟨⟨e, 0, he⟩⟩
  have hle : (j : ℕ∞) ≤ leftGlobalDim A := by
    unfold leftGlobalDim
    exact le_iSup_of_le X (le_iSup_of_le Y (le_iSup_of_le j (le_iSup (fun _ => (j : ℕ∞)) h)))
  exact (not_le_of_gt hj) (ENat.natCast_le_natCast.mp (hle.trans hd))

private lemma injective_of_long_tower {A : Type} [Ring A] {d m : ℕ}
    (hd : leftGlobalDim A ≤ (d : ℕ∞)) (hm : d < m) (hTower : HasDomDimGe A m) :
    Injective (ModuleCat.of A A) := by
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  obtain ⟨K, _, _, I, _, _, _, hProjective, hInjective, f, g, ⟨e⟩, hExact⟩ := hTower
  let X (i : Fin (m + 1)) := ModuleCat.of A (K i)
  let P (i : Fin m) := ModuleCat.of A (I i)
  let S (i : Fin m) : ShortComplex (ModuleCat.{0} A) :=
    ShortComplex.moduleCatMkOfKerLERange (ModuleCat.ofHom (f i)) (ModuleCat.ofHom (g i))
      ((hExact i).2.2.ge)
  have hs (i : Fin m) : (S i).ShortExact := by
    refine
      { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker (S i)).mpr ?_
        mono_f := (ModuleCat.mono_iff_injective (S i).f).mpr ?_
        epi_g := (ModuleCat.epi_iff_surjective (S i).g).mpr ?_ }
    · exact (hExact i).2.2.symm
    · exact (hExact i).1
    · exact (hExact i).2.1
  have hInj (i : Fin m) : Injective (P i) :=
    (Module.injective_iff_injective_object A (I i)).1 (hInjective i)
  have hProj (i : Fin m) : Projective (P i) :=
    (IsProjective.iff_projective (R := A) (I i)).1 (hProjective i)
  have hShift (i : Fin (m + 1)) (Y : ModuleCat.{0} A) (j : ℕ)
      (hj : 0 < j) (hij : d < j + i.val) (a : Ext.{0} Y (X i) j) : a = 0 := by
    induction i using Fin.induction generalizing j with
    | zero => exact global_ext_zero hd (by simpa using hij) a
    | succ i ih =>
      let : Injective (S i).X₂ := hInj i
      have hDegree : d < (j + 1) + i.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc] at hij ⊢
        omega
      have hComp : a.comp (hs i).extClass (rfl : j + 1 = j + 1) = 0 :=
        ih (j + 1) (by omega) hDegree _
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ Y (hs i) a rfl hComp
      have hz : b = 0 := by
        obtain _ | j := j
        · omega
        · exact b.eq_zero_of_injective
      exact hb.symm.trans ((congrArg
        (fun t : Ext Y (S i).X₂ j => t.comp (Ext.mk₀ (S i).g) (add_zero j)) hz).trans
          (Ext.zero_comp Y j (Ext.mk₀ (S i).g) j (add_zero j)))
  let i : Fin m := ⟨d, hm⟩
  have hi : Injective (X i.castSucc) := by
    apply injective_iff_subsingleton_ext_one.mpr
    intro Y
    apply subsingleton_of_forall_eq 0
    exact hShift i.castSucc Y 1 (by omega) (by change d < 1 + d; omega)
  have hp : Projective (X i.castSucc) := by
    let : Injective (S i).X₁ := hi
    let : Projective (P i) := hProj i
    let split := (hs i).splittingOfInjective
    exact (show Retract (X i.castSucc) (P i) from ⟨(S i).f, split.r, split.f_r⟩).projective
  have descend (j : Fin (m + 1)) (hpj : Projective (X j)) (hij : Injective (X j)) :
      Injective (X 0) := by
    induction j using Fin.induction with
    | zero => exact hij
    | succ j ih =>
      let : Projective (S j).X₃ := hpj
      let : Projective (P j) := hProj j
      let : Injective (P j) := hInj j
      let split := (hs j).splittingOfProjective
      let r : Retract (X j.castSucc) (P j) := ⟨(S j).f, split.r, split.f_r⟩
      exact ih r.projective r.injective
  exact Injective.of_iso e.toModuleIso (descend i.castSucc hp hi)

private lemma tower_of_injective {A : Type} [Ring A] (h : Injective (ModuleCat.of A A))
    (d : ℕ) : HasDomDimGe A d := by
  let X := ModuleCat.of A A
  let : Injective X := h
  let e := ModuleCat.biprodIsoProd X X
  have hP : Projective (ModuleCat.of A (A × A)) := Projective.of_iso e inferInstance
  have hI : Injective (ModuleCat.of A (A × A)) := Injective.of_iso e inferInstance
  refine ⟨fun _ => A, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => A × A, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => (IsProjective.iff_projective (R := A) (A × A)).2 hP,
    fun _ => (Module.injective_iff_injective_object A (A × A)).2 hI,
    fun _ => LinearMap.inl A A A, fun _ => LinearMap.snd A A A,
    ⟨LinearEquiv.refl A A⟩, ?_⟩
  intro j
  refine ⟨fun _ _ hf => congrArg Prod.fst hf, fun a => ⟨(0, a), rfl⟩, ?_⟩
  ext p
  constructor
  · intro hp
    have hs : p.2 = 0 := hp
    exact ⟨p.1, Prod.ext rfl hs.symm⟩
  · rintro ⟨a, rfl⟩
    rfl

private lemma le_dom_of_tower {A : Type} [Ring A] {d : ℕ} (h : HasDomDimGe A d) :
    (d : ℕ∞) ≤ domDim A :=
  le_iSup_of_le d (le_iSup (fun _ : HasDomDimGe A d => (d : ℕ∞)) h)

private lemma not_injective_of_finite_dom {A : Type} [Ring A] (h : domDim A < ⊤) :
    ¬ Injective (ModuleCat.of A A) := by
  intro hI
  obtain ⟨d, hd⟩ := ENat.exists_nat_gt (ne_of_lt h)
  exact (not_le_of_gt hd) (le_dom_of_tower (tower_of_injective hI d))

private lemma dom_le_global_of_not_injective {A : Type} [Ring A] (h : leftGlobalDim A < ⊤)
    (hI : ¬ Injective (ModuleCat.of A A)) : domDim A ≤ leftGlobalDim A := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt h)
  unfold domDim
  refine iSup_le fun m => iSup_le fun hTower => ?_
  rw [← hd]
  apply ENat.natCast_le_natCast.mpr
  exact le_of_not_gt fun hdm => hI (injective_of_long_tower hd.ge hdm hTower)

/-- In the finite global dimension case the Ext spectrum is bounded by twice the number
of simple modules minus two. -/
def H1 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (A : Type) [Ring A] [Algebra K A]
    [Module.Finite K A], 1 ≤ n → IsRepFinite A → HasNumSimpleModules A n → leftGlobalDim A < ⊤ →
    letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
    ∀ (X Y : ModuleCat.{0} A) (j : ℕ), 2 * n - 2 < j → Subsingleton (Ext.{0} X Y j)

/-- In the infinite global dimension case finite dominant dimension precludes longer
projective-injective towers. -/
def H2 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (A : Type) [Ring A] [Algebra K A]
    [Module.Finite K A], 1 ≤ n → IsRepFinite A → HasNumSimpleModules A n →
    leftGlobalDim A = ⊤ → domDim A < ⊤ → ∀ d, HasDomDimGe A d → d ≤ 2 * n - 2

/-- Sharp examples have finite global dimension, a noninjective regular module, and a
projective-injective tower of the indicated length. -/
def H3 : Prop := ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
  ∃ (A : Type) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A),
    IsRepFinite A ∧ HasNumSimpleModules A n ∧ leftGlobalDim A < ⊤ ∧
    ¬ Injective (ModuleCat.of A A) ∧ HasDomDimGe A (2 * n - 2)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_280523.main := by
  intro h₁ h₂ h₃ K _ n hn
  let d := 2 * n - 2
  have globalBound (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
      (hr : IsRepFinite A) (hs : HasNumSimpleModules A n) (hf : leftGlobalDim A < ⊤) :
      leftGlobalDim A ≤ (d : ℕ∞) := by
    unfold leftGlobalDim
    refine iSup_le fun X => iSup_le fun Y => iSup_le fun j => iSup_le fun h => ?_
    exact ENat.natCast_le_natCast.mpr (le_of_not_gt fun hj =>
      (not_subsingleton_iff_nontrivial.mpr h) (h₁ K n A hn hr hs hf X Y j hj))
  have domBound (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
      (hr : IsRepFinite A) (hs : HasNumSimpleModules A n) (hf : domDim A < ⊤) :
      domDim A ≤ (d : ℕ∞) := by
    by_cases h : leftGlobalDim A = ⊤
    · unfold domDim
      exact iSup_le fun j => iSup_le fun ht => ENat.natCast_le_natCast.mpr (h₂ K n A hn hr hs h hf j ht)
    · exact (dom_le_global_of_not_injective (lt_top_iff_ne_top.mpr h)
        (not_injective_of_finite_dom hf)).trans (globalBound A hr hs (lt_top_iff_ne_top.mpr h))
  constructor
  · apply le_antisymm
    · exact iSup_le fun A => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun hr => iSup_le fun hs => iSup_le fun hf => globalBound A hr hs hf
    · by_cases h : 2 ≤ n
      · obtain ⟨A, _, _, _, hr, hs, hf, hi, ht⟩ := h₃ K n h
        have hle : (d : ℕ∞) ≤ domDim A := le_dom_of_tower ht
        refine hle.trans ((dom_le_global_of_not_injective hf hi).trans ?_)
        apply le_iSup_of_le A
        apply le_iSup_of_le ‹Ring A›
        apply le_iSup_of_le ‹Algebra K A›
        apply le_iSup_of_le ‹Module.Finite K A›
        apply le_iSup_of_le hr
        apply le_iSup_of_le hs
        exact le_iSup (fun _ : leftGlobalDim A < ⊤ => leftGlobalDim A) hf
      · have hz : d = 0 := by dsimp [d]; omega
        change (d : ℕ∞) ≤ _
        simp [hz]
  · apply le_antisymm
    · exact iSup_le fun A => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun hr => iSup_le fun hs => iSup_le fun hf => domBound A hr hs hf
    · by_cases h : 2 ≤ n
      · obtain ⟨A, _, _, _, hr, hs, hf, hi, ht⟩ := h₃ K n h
        have hle : (d : ℕ∞) ≤ domDim A := le_dom_of_tower ht
        have hfin := (dom_le_global_of_not_injective hf hi).trans_lt hf
        refine hle.trans ?_
        apply le_iSup_of_le A
        apply le_iSup_of_le ‹Ring A›
        apply le_iSup_of_le ‹Algebra K A›
        apply le_iSup_of_le ‹Module.Finite K A›
        apply le_iSup_of_le hr
        apply le_iSup_of_le hs
        exact le_iSup (fun _ : domDim A < ⊤ => domDim A) hfin
      · have hz : d = 0 := by dsimp [d]; omega
        change (d : ℕ∞) ≤ _
        simp [hz]

end OMA.R_mo_280523_R1
