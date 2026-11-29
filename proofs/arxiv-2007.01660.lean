import OMAStatements.S_arxiv_2007_01660

open Set OMA.S_arxiv_2007_01660

noncomputable section

/-- Lift a real-valued one-form on the circle to the real covering line and
give its coefficient in the standard tangent coordinate. Equivariance under
all rotations is the last field. -/
private def CircleForm :=
  {f : ℝ → ℝ // ContDiff ℝ ⊤ f ∧ Function.Periodic f 1 ∧
    ∀ x t : ℝ, f (x + t) = f x}

private def constantForm (c : ℝ) : CircleForm :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl, fun _ _ => rfl⟩

private theorem form_const (ω : CircleForm) (x : ℝ) : ω.val x = ω.val 0 := by
  simpa only [zero_add] using ω.property.2.2 0 x

private theorem form_coordinate_injective :
    Function.Injective (fun ω : CircleForm => ω.val 0) := by
  intro a b h
  apply Subtype.ext
  funext x
  exact (form_const a x).trans (h.trans (form_const b x).symm)

private abbrev Rotation := Multiplicative (AddCircle (1 : ℝ))
private abbrev OriginalConnection := Additive PUnit

private def zeroExtension (B : Set (univ : Set CircleForm)) (hB : B.Nonempty) :
    Extension (fun _ : OriginalConnection => 0)
      (fun (_ : Rotation) (a : CircleForm) => a) univ where
  correctionDomain := B
  nonempty := hB
  extendedAction := fun _ => 0
  gaugeInvariant := by intros; rfl
  correction := fun _ => 0
  delta := fun _ => 0
  agrees := by intro a; simp

/--
Use the basic extension from the trivial group to the circle over a point,
with principal bundle total space the circle. The original connection is
unique and the original YMT action is the one from the zero pairing.
The circle gauge transformations are rotations, and equivariance gives
trivial gauge pullback in the chosen coordinates. Vertical normalization
requires that the coefficient of the form be 1.
-/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_01660.main) := by
  intro h
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : MetricSpace CircleForm := MetricSpace.induced
    (fun a => a.val 0) form_coordinate_injective inferInstance
  let : CompleteSpace CircleForm := by
    have hi : Isometry (fun a : CircleForm => a.val 0) :=
      Isometry.of_dist_eq fun _ _ => rfl
    exact (hi.isUniformInducing.completeSpace_congr
      (fun c => ⟨constantForm c, rfl⟩)).mpr inferInstance
  let : MulAction Rotation CircleForm :=
    { smul := fun _ a => a
      one_smul := fun a => rfl
      mul_smul := fun _ _ _ => rfl }
  let vertical (a : CircleForm) (_ : Rotation) (v : ℝ) := a.val 0 * v
  let conn : Set CircleForm := {a | ∀ p v, vertical a p v = v}
  let d := full conn (fun (_ : Rotation) (a : CircleForm) => a)
  let e := zeroExtension {⟨constantForm 0, mem_univ _⟩} (singleton_nonempty _)
  let f := zeroExtension univ ⟨⟨constantForm 0, mem_univ _⟩, mem_univ _⟩
  let curvature : OriginalConnection → (Fin 0 → ℝ) := fun _ => 0
  let pairing : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ) →ₗ[ℝ] ℝ := 0
  let integrate : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  have hm := h Rotation CircleForm OriginalConnection Rotation PUnit Rotation ℝ
    (Fin 0 → ℝ) ℝ (1 : PUnit →* Rotation) vertical curvature pairing integrate
    (fun _ _ _ => Subsingleton.elim _ _) ⟨constantForm 1, by intro p v; exact one_mul v⟩
  have ha : ymtAction curvature pairing integrate = fun _ => 0 := by
    funext D
    simp [ymtAction, pairing]
  rw [ha] at hm
  obtain ⟨R, Γ, r, group, act, add, mod, hinj, hproj, hsum, hs⟩ := hm
  let : AddCommGroup (Extension (fun _ : OriginalConnection => 0)
      (fun (_ : Rotation) (a : CircleForm) => a) (univ : Set CircleForm)) := add d
  have hee : IsSum e e e := by
    refine ⟨?_, fun _ => ⟨fun ha => ⟨ha, ha⟩, And.left⟩, ?_⟩
    · intro a
      exact (add_zero (0 : ℝ)).symm
    · intro a hx hy hz
      exact ⟨(add_zero (0 : ℝ)).symm, Subsingleton.elim _ _⟩
  have hef : IsSum e e f := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact (add_zero (0 : ℝ)).symm
    · intro a
      exact ⟨fun ha => ⟨ha, mem_univ _⟩, And.left⟩
    · intro a hx hy hz
      exact ⟨(add_zero (0 : ℝ)).symm, Subsingleton.elim _ _⟩
  have same : e = f := add_left_cancel
    ((hsum d e e e hee).trans (hsum d e f e hef).symm)
  have contra : (⟨constantForm 1, mem_univ _⟩ : (univ : Set CircleForm)) ∈
      e.correctionDomain := by
    rw [same]
    trivial
  have : (1 : ℝ) = 0 :=
    congrArg (fun a : (univ : Set CircleForm) => a.val.val 0) (mem_singleton_iff.mp contra)
  norm_num at this

end
