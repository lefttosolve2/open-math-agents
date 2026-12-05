import OMAStatements.S_mo_130667

namespace MO130667

open scoped commutatorElement

instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev F := ZMod 3

structure Heisenberg where
  x : F
  y : F
  z : F

lemma coordinates {a b : Heisenberg} (hx : a.x = b.x) (hy : a.y = b.y)
    (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

instance : Mul Heisenberg :=
  ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩

instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heisenberg := ⟨fun a => ⟨-a.x, -a.y, a.x * a.y - a.z⟩⟩

@[simp] lemma mul_x (a b : Heisenberg) : (a * b).x = a.x + b.x := rfl
@[simp] lemma mul_y (a b : Heisenberg) : (a * b).y = a.y + b.y := rfl
@[simp] lemma mul_z (a b : Heisenberg) :
    (a * b).z = a.z + b.z + a.x * b.y := rfl

@[simp] lemma inv_x (a : Heisenberg) : (a⁻¹).x = -a.x := rfl
@[simp] lemma inv_y (a : Heisenberg) : (a⁻¹).y = -a.y := rfl
@[simp] lemma inv_z (a : Heisenberg) : (a⁻¹).z = a.x * a.y - a.z := rfl

lemma one_eq : (1 : Heisenberg) = ⟨0, 0, 0⟩ := rfl

instance : Group Heisenberg where
  mul_assoc a b c := by apply coordinates <;> simp <;> ring
  one_mul a := by apply coordinates <;> simp [one_eq]
  mul_one a := by apply coordinates <;> simp [one_eq]
  inv_mul_cancel a := by apply coordinates <;> simp [one_eq]

def tripleEquiv : Heisenberg ≃ F × F × F where
  toFun a := (a.x, a.y, a.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv a := by cases a; rfl
  right_inv t := by cases t; rfl

instance : Finite Heisenberg := Finite.of_equiv _ tripleEquiv.symm

lemma card_group : Nat.card Heisenberg = 3 ^ (2 * 1 + 1) := by
  rw [Nat.card_congr tripleEquiv]
  norm_num [Nat.card_prod, Nat.card_zmod]

lemma center_iff (a : Heisenberg) : a ∈ Subgroup.center Heisenberg ↔ a.x = 0 ∧ a.y = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have hx := congrArg Heisenberg.z (h ⟨0, 1, 0⟩)
    have hy := congrArg Heisenberg.z (h ⟨1, 0, 0⟩)
    simp at hx hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩ b
    apply coordinates <;> simp [hx, hy, add_comm]

def centerEquiv : Subgroup.center Heisenberg ≃ F where
  toFun a := a.1.z
  invFun t := ⟨⟨0, 0, t⟩, (center_iff _).2 ⟨rfl, rfl⟩⟩
  left_inv a := by
    obtain ⟨hx, hy⟩ := (center_iff a.1).1 a.2
    exact Subtype.ext (coordinates hx.symm hy.symm rfl)
  right_inv _ := rfl

lemma commutator_coords (a b : Heisenberg) :
    ⁅a, b⁆ = ⟨0, 0, a.x * b.y - b.x * a.y⟩ := by
  apply coordinates <;> simp [commutatorElement_def]
  ring

lemma commutator_eq_center : commutator Heisenberg = Subgroup.center Heisenberg := by
  apply le_antisymm
  · change ⁅(⊤ : Subgroup Heisenberg), ⊤⁆ ≤ _
    exact Subgroup.commutator_le.mpr (fun a _ b _ => by
      rw [commutator_coords, center_iff]
      exact ⟨rfl, rfl⟩)
  · intro a ha
    obtain ⟨hx, hy⟩ := (center_iff a).1 ha
    have heq : ⁅(⟨a.z, 0, 0⟩ : Heisenberg), ⟨0, 1, 0⟩⁆ = a := by
      rw [commutator_coords]
      exact coordinates hx.symm hy.symm (by simp)
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

def xCoord : Heisenberg →* Multiplicative F where
  toFun a := Multiplicative.ofAdd a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def yCoord : Heisenberg →* Multiplicative F where
  toFun a := Multiplicative.ofAdd a.y
  map_one' := rfl
  map_mul' _ _ := rfl

lemma coord_ker_coatom (f : Heisenberg →* Multiplicative F)
    (hf : Function.Surjective f) : IsCoatom f.ker := by
  have : Fact (Nat.card (Multiplicative F)).Prime := ⟨by
    change (Nat.card F).Prime
    simpa using (show Nat.Prime 3 from by decide)⟩
  exact Subgroup.isCoatom_comap_of_surjective hf
    ⟨bot_ne_top, fun H hH => H.eq_bot_or_eq_top_of_prime_card.resolve_left hH.ne'⟩

lemma frattini_le_center : frattini Heisenberg ≤ Subgroup.center Heisenberg := by
  intro a ha
  exact (center_iff a).2
    ⟨frattini_le_coatom (coord_ker_coatom xCoord fun t => ⟨⟨t.toAdd, 0, 0⟩, rfl⟩) ha,
     frattini_le_coatom (coord_ker_coatom yCoord fun t => ⟨⟨0, t.toAdd, 0⟩, rfl⟩) ha⟩

lemma center_le_frattini : Subgroup.center Heisenberg ≤ frattini Heisenberg := by
  rw [← commutator_eq_center, frattini, Order.radical]
  refine le_iInf₂ fun M hM => ?_
  have : Group.IsNilpotent Heisenberg := (IsPGroup.of_card card_group).isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  let e : Subgroup (Heisenberg ⧸ M) ≃o Set.Ici M := QuotientGroup.comapMk'OrderIso M
  have : IsSimpleGroup (Heisenberg ⧸ M) := by
    have : IsSimpleOrder (Subgroup (Heisenberg ⧸ M)) :=
      e.isSimpleOrder_iff.mpr (Set.isSimpleOrder_Ici_iff_isCoatom.mpr hM)
    have hnontriv : Nontrivial (Heisenberg ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
    exact ⟨fun H _ => eq_bot_or_eq_top H⟩
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance

lemma extraspecial : OMA.S_mo_130667.Extraspecial Heisenberg 3 := by
  refine ⟨?_, commutator_eq_center, le_antisymm frattini_le_center center_le_frattini⟩
  simp [Nat.card_congr centerEquiv]


open OMA.S_mo_130667

abbrev Mat := Matrix (Fin 3) (Fin 3) F
abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) F

def mat (a : Heisenberg) : Mat :=
  !![1, a.x, a.z; 0, 1, a.y; 0, 0, 1]

lemma mat_mul (a b : Heisenberg) : mat (a * b) = mat a * mat b := by
  simp [mat, add_comm, add_left_comm, add_assoc]

def rep : Heisenberg →* GL3 where
  toFun a := Matrix.GeneralLinearGroup.mkOfDetNeZero (mat a) (by
    simp [mat, Matrix.det_fin_three])
  map_one' := Units.ext (by
    change mat 1 = 1
    rw [one_eq, Matrix.one_fin_three]
    rfl)
  map_mul' a b := Units.ext (mat_mul a b)

lemma rep_injective : Function.Injective rep := by
  intro a b h
  apply coordinates
  · exact congrArg (fun u : GL3 => (u : Mat) 0 1) h
  · exact congrArg (fun u : GL3 => (u : Mat) 1 2) h
  · exact congrArg (fun u : GL3 => (u : Mat) 0 2) h

def twist : Heisenberg ≃* Heisenberg where
  toFun a := ⟨a.y, -a.x, a.z - a.x * a.y⟩
  invFun a := ⟨-a.y, a.x, a.z - a.x * a.y⟩
  left_inv a := by
    apply coordinates
    · simp
    · rfl
    · simp [mul_comm]
  right_inv a := by
    apply coordinates
    · rfl
    · simp
    · simp [mul_comm]
  map_mul' a b := by
    apply coordinates
    · rfl
    · exact neg_add _ _
    · change (a.z + b.z + a.x * b.y) - (a.x + b.x) * (a.y + b.y) =
          (a.z - a.x * a.y) + (b.z - b.x * b.y) + a.y * -b.x
      ring

lemma twist_fixes_center : FixesCenter twist := by
  intro a ha
  obtain ⟨hx, hy⟩ := (center_iff a).1 ha
  apply coordinates <;> simp [twist, hx, hy]

def xGen : Heisenberg := ⟨1, 0, 0⟩
def yGen : Heisenberg := ⟨0, 1, 0⟩

lemma matrix_relation : mat (yGen * xGen) + 1 = mat yGen + mat xGen := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma twist_breaks_relation :
    mat (twist (yGen * xGen)) + 1 ≠ mat (twist yGen) + mat (twist xGen) := by
  intro h
  have hz : (-1 : F) = 0 := congrArg (fun m : Mat => m 0 2) h
  exact (by decide : (-1 : F) ≠ 0) hz

lemma twist_not_induced : ¬ InducedBySL rep twist := by
  rintro ⟨s, hs⟩
  let u := Matrix.SpecialLinearGroup.toGL s
  let S : Mat := ↑u
  have intertwine (g : Heisenberg) : mat (twist g) * S = S * mat g := by
    have h : rep (twist g) * u = u * rep g := by
      simpa [u, mul_assoc] using congrArg (fun v : GL3 => v * u) (hs g)
    exact congrArg (fun v : GL3 => (v : Mat)) h
  have h : (mat (twist (yGen * xGen)) + 1) * S =
      (mat (twist yGen) + mat (twist xGen)) * S := by
    calc
      _ = S * (mat (yGen * xGen) + 1) := by
        simp only [add_mul, mul_add, one_mul, mul_one, intertwine]
      _ = S * (mat yGen + mat xGen) := by rw [matrix_relation]
      _ = _ := by simp only [add_mul, mul_add, intertwine]
  have hunit : S * (↑u⁻¹ : Mat) = 1 := u.val_inv
  have hh := congrArg (fun m : Mat => m * (↑u⁻¹ : Mat)) h
  apply twist_breaks_relation
  simpa only [mul_assoc, hunit, mul_one] using hh

end MO130667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130667.main) := by
  intro h
  open MO130667 in
    exact twist_not_induced
      ((h Heisenberg 3 1 (by decide) (by decide) card_group extraspecial
        F (Fin 3) rep rep_injective).1 twist twist_fixes_center)

