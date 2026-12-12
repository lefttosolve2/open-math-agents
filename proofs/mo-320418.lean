import OMAStatements.S_mo_320418

/-!
# A rectangular presentation of the kernel and its conjugation module

Credit: @czm111111
Source: https://mathoverflow.net/questions/320418

The row embeddings commute after passing to F/R. Their product is inverse
to reading off the rows. Restricting F → F/N to R now presents the kernel.
Taking the commutator subgroup inside R gives the full abelianization.
-/

noncomputable section

namespace OMA.Rectangular

open OMA.S_mo_320418 Subgroup
open scoped commutatorElement

variable {k l k' l' : ℕ} {L : Laws}

lemma transportLaw {X Y : Type} (f : FreeGroup X →* FreeGroup Y)
    {x : FreeGroup X} (hx : x ∈ instancesOf L X) : f x ∈ instancesOf L Y := by
  obtain ⟨w, hw, a, rfl⟩ := hx
  exact ⟨w, hw, f.comp a, rfl⟩

lemma read_row (i j : Fin k) (x : FreeGroup (Fin l)) :
    readRow i (row j x) = if i = j then x else 1 := by
  by_cases h : i = j
  · have e : (readRow i).comp (row j) = MonoidHom.id (FreeGroup (Fin l)) := by
      apply FreeGroup.ext_hom
      intro u
      simp [readRow, row, h]
    rw [if_pos h]
    exact DFunLike.congr_fun e x
  · have e : (readRow i).comp (row j) = (1 : FreeGroup (Fin l) →* FreeGroup (Fin l)) := by
      apply FreeGroup.ext_hom
      intro u
      simp [readRow, row, h]
    rw [if_neg h]
    exact DFunLike.congr_fun e x

lemma project_row (i : Fin k) (x : FreeGroup (Fin l)) :
    project L k l (row i x) =
      Pi.mulSingle i (QuotientGroup.mk' (normalClosure (instancesOf L (Fin l))) x) := by
  funext j
  change QuotientGroup.mk' _ (readRow j (row i x)) = _
  rw [read_row, Pi.mulSingle_apply]
  split <;> simp

lemma source_le (L : Laws) (k l : ℕ) : N L k l ≤ R L k l := by
  apply normalClosure_le_normal
  rintro x (hx | ⟨i, i', j, rfl⟩)
  · exact subset_normalClosure (Or.inl hx)
  · by_cases h : i = i'
    · subst i'
      rw [commutatorElement_eq_one_iff_commute.mpr (Commute.refl _)]
      exact one_mem _
    · apply subset_normalClosure
      exact Or.inr ⟨i, i', h, FreeGroup.of j, FreeGroup.of j, by simp [row]⟩

lemma rows_le (L : Laws) (k l : ℕ) : R L k l ≤ (project L k l).ker := by
  apply normalClosure_le_normal
  rintro x (hx | ⟨i, j, hij, u, v, rfl⟩)
  · change project L k l x = 1
    funext i
    exact (QuotientGroup.eq_one_iff _).mpr
      (subset_normalClosure (transportLaw (readRow i) hx))
  · change project L k l ⁅row i u, row j v⁆ = 1
    rw [map_commutatorElement, project_row, project_row,
      commutatorElement_eq_one_iff_mul_comm]
    funext a
    by_cases h : a = i
    · subst a
      simp [hij]
    · simp [Pi.mulSingle_apply, h]

/-- The copy of one relatively free group in the mixed quotient. -/
def putRow (L : Laws) (k l : ℕ) (i : Fin k) :
    RelFree L l →* (Words k l ⧸ R L k l) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (row i)) (by
    apply normalClosure_le_normal
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr
      (subset_normalClosure (Or.inl (transportLaw (row i) hx))))

lemma put_comm (L : Laws) (k l : ℕ) :
    Pairwise fun i j => ∀ x y, Commute (putRow L k l i x) (putRow L k l j y) := by
  intro i j h x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ y
  change Commute (QuotientGroup.mk' (R L k l) (row i a))
    (QuotientGroup.mk' (R L k l) (row j b))
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (subset_normalClosure (Or.inr ⟨i, j, h, a, b, rfl⟩))

def assemble (L : Laws) (k l : ℕ) : ProductRows L k l →* (Words k l ⧸ R L k l) :=
  MonoidHom.noncommPiCoprod (putRow L k l) (put_comm L k l)

lemma assemble_single (i : Fin k) (u : FreeGroup (Fin l)) :
    assemble L k l (Pi.mulSingle i
      (QuotientGroup.mk' (normalClosure (instancesOf L (Fin l))) u)) =
      QuotientGroup.mk' (R L k l) (row i u) := by
  rw [assemble, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

lemma assemble_project (L : Laws) (k l : ℕ) :
    (assemble L k l).comp (project L k l) = QuotientGroup.mk' (R L k l) := by
  apply FreeGroup.ext_hom
  rintro ⟨i, j⟩
  have cell : FreeGroup.of (i, j) = row i (FreeGroup.of j) := by simp [row]
  rw [cell, MonoidHom.comp_apply, project_row, assemble_single]

lemma project_kernel (L : Laws) (k l : ℕ) : (project L k l).ker = R L k l := by
  refine le_antisymm (fun x hx => ?_) (rows_le L k l)
  change project L k l x = 1 at hx
  apply (QuotientGroup.eq_one_iff x).mp
  change QuotientGroup.mk' (R L k l) x = 1
  rw [← assemble_project, MonoidHom.comp_apply, hx, map_one]

lemma project_surj (L : Laws) (k l : ℕ) : Function.Surjective (project L k l) := by
  let f := QuotientGroup.lift (R L k l) (project L k l) (rows_le L k l)
  have e : f.comp (assemble L k l) = MonoidHom.id (ProductRows L k l) := by
    apply MonoidHom.pi_ext
    intro i x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [MonoidHom.comp_apply, assemble_single]
    exact project_row i u
  intro y
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective _ (assemble L k l y)
  refine ⟨w, ?_⟩
  change f (QuotientGroup.mk' (R L k l) w) = y
  rw [hw, ← MonoidHom.comp_apply, e]
  rfl

section

variable {A B : Type} [Group A] [Group B]

lemma ab_surj (q : A →* B) (hq : Function.Surjective q) :
    Function.Surjective (Abelianization.of.comp q) := by
  rintro ⟨x⟩
  obtain ⟨y, rfl⟩ := hq x
  exact ⟨y, rfl⟩

lemma ab_kernel (q : A →* B) (hq : Function.Surjective q) :
    (Abelianization.of.comp q).ker = q.ker ⊔ commutator A := by
  have he : (commutator A).map q = commutator B := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hq, _root_.commutator_def]
  rw [← MonoidHom.comap_ker, Abelianization.ker_of, ← he, comap_map_eq, sup_comm]

/-- Conjugate elements of the kernel before passing to their classes. -/
def conjugate (p : A →* B) : A →* MulAut (Abelianization p.ker) where
  toFun x := (MulAut.conjNormal (H := p.ker) x).abelianizationCongr
  map_one' := by
    apply MulEquiv.ext
    rintro ⟨y⟩
    change Abelianization.of (MulAut.conjNormal (1 : A) y) = Abelianization.of y
    rw [map_one]
    rfl
  map_mul' x y := by
    apply MulEquiv.ext
    rintro ⟨z⟩
    change Abelianization.of (MulAut.conjNormal (x * y) z) =
      Abelianization.of (MulAut.conjNormal x (MulAut.conjNormal y z))
    rw [map_mul]
    rfl

lemma inner_trivial (p : A →* B) : p.ker ≤ (conjugate p).ker := by
  intro x hx
  change conjugate p x = 1
  apply MulEquiv.ext
  rintro ⟨y⟩
  let k : p.ker := ⟨x, hx⟩
  change Abelianization.of (MulAut.conjNormal (k : A) y) = Abelianization.of y
  rw [MulAut.conjNormal_val]
  change Abelianization.of (k * y * k⁻¹) = Abelianization.of y
  rw [map_mul, map_mul, map_inv, mul_comm (Abelianization.of k), mul_inv_cancel_right]

lemma action_exists (p : A →* B) (hp : Function.Surjective p) :
    ∃ action : B →* MulAut (Abelianization p.ker),
      ∀ (g : A) (r : p.ker),
        action (p g) (Abelianization.of r) =
          Abelianization.of (MulAut.conjNormal g r) := by
  let F := p.liftOfSurjective (G₃ := MulAut (Abelianization p.ker)) hp
  let v : {f : A →* MulAut (Abelianization p.ker) // p.ker ≤ f.ker} :=
    ⟨conjugate p, inner_trivial p⟩
  have hv : (F v).comp p = conjugate p := congrArg Subtype.val (F.symm_apply_apply v)
  refine ⟨F v, fun g r => ?_⟩
  rw [← MonoidHom.comp_apply, hv]
  rfl

end

section ChangeGrid

variable (f : Fin k → Option (Fin k')) (g : Fin l → Option (Fin l'))

lemma change_columns (L : Laws) :
    N L k l ≤ (N L k' l').comap (renameCells f g) := by
  apply normalClosure_le_normal
  rintro x (hx | ⟨i, j, t, rfl⟩)
  · exact subset_normalClosure (Or.inl (transportLaw (renameCells f g) hx))
  · change renameCells f g _ ∈ N L k' l'
    rw [map_commutatorElement]
    cases hi : f i <;> cases hj : f j <;> cases ht : g t <;>
      simp [renameCells, hi, hj, ht]
    exact subset_normalClosure (Or.inr ⟨_, _, _, rfl⟩)

def changeLetters (g : Fin l → Option (Fin l')) : FreeGroup (Fin l) →* FreeGroup (Fin l') :=
  FreeGroup.lift fun j => match g j with
    | none => 1
    | some t => FreeGroup.of t

lemma erase_row {i : Fin k} (hi : f i = none) (x : FreeGroup (Fin l)) :
    renameCells f g (row i x) = 1 := by
  have h : (renameCells f g).comp (row i) = (1 : FreeGroup (Fin l) →* Words k' l') := by
    apply FreeGroup.ext_hom
    intro j
    simp [row, renameCells, hi]
  exact DFunLike.congr_fun h x

lemma send_row {i : Fin k} {a : Fin k'} (hi : f i = some a) (x : FreeGroup (Fin l)) :
    renameCells f g (row i x) = row a (changeLetters g x) := by
  have h : (renameCells f g).comp (row i) = (row a).comp (changeLetters g) := by
    apply FreeGroup.ext_hom
    intro j
    cases hj : g j <;> simp [row, renameCells, changeLetters, hi, hj]
  exact DFunLike.congr_fun h x

lemma change_mixed (L : Laws) (hf : ∀ i j r, f i = some r → f j = some r → i = j) :
    R L k l ≤ (R L k' l').comap (renameCells f g) := by
  apply normalClosure_le_normal
  rintro x (hx | ⟨i, j, hij, u, v, rfl⟩)
  · exact subset_normalClosure (Or.inl (transportLaw (renameCells f g) hx))
  · change renameCells f g _ ∈ R L k' l'
    rw [map_commutatorElement]
    cases hi : f i with
    | none => simp [erase_row f g hi]
    | some i' =>
      cases hj : f j with
      | none => simp [erase_row f g hj]
      | some j' =>
        have h : i' ≠ j' := by
          rintro rfl
          exact hij (hf i j _ hi hj)
        rw [send_row f g hi, send_row f g hj]
        exact subset_normalClosure (Or.inr ⟨_, _, h, _, _, rfl⟩)

lemma rename_id (k l : ℕ) :
    renameCells (@some (Fin k)) (@some (Fin l)) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro ⟨i, j⟩
  simp [renameCells]

lemma rename_comp {k'' l'' : ℕ} (u : Fin k' → Option (Fin k'')) (v : Fin l' → Option (Fin l'')) :
    (renameCells u v).comp (renameCells f g) =
      renameCells (fun i => (f i).bind u) (fun j => (g j).bind v) := by
  apply FreeGroup.ext_hom
  rintro ⟨i, j⟩
  cases hi : f i <;> cases hj : g j <;> simp [renameCells, hi, hj]

end ChangeGrid

end OMA.Rectangular

open OMA.S_mo_320418 OMA.Rectangular

theorem OMA.solution : type_of% @OMA.S_mo_320418.main := by
  refine ⟨?_, fun L _ _ _ _ f g hf =>
    ⟨change_columns f g L, change_mixed f g L hf⟩, rename_id,
    fun _ _ _ _ _ _ f g u v => rename_comp f g u v⟩
  intro L k l
  let m := QuotientGroup.mk' (N L k l)
  let p : Source L k l →* ProductRows L k l :=
    QuotientGroup.lift _ (project L k l) ((source_le L k l).trans (rows_le L k l))
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨x, hx⟩ := project_surj L k l z
    exact ⟨m x, hx⟩
  let q : R L k l →* p.ker :=
    (m.comp (R L k l).subtype).codRestrict _ (fun x => rows_le L k l x.property)
  have hq : Function.Surjective q := by
    rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ z
    have hw : w ∈ R L k l := by
      rw [← project_kernel]
      exact hz
    exact ⟨⟨w, hw⟩, rfl⟩
  have hker : q.ker = (N L k l).comap (R L k l).subtype := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff _
  obtain ⟨action, hact⟩ := action_exists p hp
  refine ⟨project_kernel L k l, source_le L k l, p, hp, fun _ => rfl, q, fun _ => rfl,
    hq, hker, ab_surj q hq, (ab_kernel q hq).trans (by rw [hker]), action, ?_⟩
  intro x r
  refine (hact (m x) (q r)).trans ?_
  apply congrArg Abelianization.of
  apply Subtype.ext
  rw [MulAut.conjNormal_apply]
  change m x * m r.val * (m x)⁻¹ = m (x * r.val * x⁻¹)
  rw [map_mul, map_mul, map_inv]

end
