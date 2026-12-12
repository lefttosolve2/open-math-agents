import OMAStatements.S_mo_157586


namespace OMA.MO157586Proof

variable {G : Type*} [Group G]

def shift (H : Subgroup G) : G →* MulAut (G ⧸ H → G) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      invFun := fun f x => f (g • x)
      left_inv := by intro f; funext x; simp [smul_smul]
      right_inv := by intro f; funext x; simp [smul_smul]
      map_mul' := by intros; rfl }
  map_one' := by ext f x; simp [MulAut.one_def]
  map_mul' := by
    intro g h
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

abbrev q4 (H : Subgroup G) :=
  SemidirectProduct (G ⧸ H → G) G (shift H)

abbrev root (H : Subgroup G) : G ⧸ H := ((1 : G) : G ⧸ H)

theorem qd (H : Subgroup G) (g : G) : g • root H = root H ↔ g ∈ H := by
  rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]

abbrev q5 (H : Subgroup G) : q4 H →* G := SemidirectProduct.rightHom

abbrev q1 (H : Subgroup G) : Subgroup (q4 H) := H.comap (q5 H)

def q9 (H : Subgroup G) : q1 H →* G where
  toFun w := w.val.left (root H)
  map_one' := rfl
  map_mul' w v := by
    have hw : w.val.right ∈ H := w.property
    have hfix : w.val.right⁻¹ • root H = root H :=
      (qd H _).2 (H.inv_mem hw)
    change w.val.left (root H) * v.val.left (w.val.right⁻¹ • root H) =
      w.val.left (root H) * v.val.left (root H)
    rw [hfix]

def q3 (H : Subgroup G) : Subgroup (q4 H) :=
  (H.comap (q9 H)).map (q1 H).subtype

theorem q7 (H : Subgroup G) (w : q4 H) :
    w ∈ q3 H ↔ w.right ∈ H ∧ w.left (root H) ∈ H := by
  constructor
  · rintro ⟨⟨w, hright⟩, hleft, rfl⟩
    exact ⟨hright, hleft⟩
  · rintro ⟨hright, hleft⟩
    exact ⟨⟨w, hright⟩, hleft, rfl⟩

theorem q0 (H : Subgroup G) : Function.Surjective (q9 H) := by
  intro g
  exact ⟨⟨SemidirectProduct.inl (fun _ => g), H.one_mem⟩, rfl⟩

theorem qe (H : Subgroup G) (w : q4 H) (f : G ⧸ H → G) :
    ((w⁻¹ * SemidirectProduct.inl f * w : q4 H).left (root H)) =
      (w.left (w.right • root H))⁻¹ * f (w.right • root H) *
        w.left (w.right • root H) := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one]
  change (w.left (w.right⁻¹⁻¹ • root H))⁻¹ * f (w.right⁻¹⁻¹ • root H) *
    w.left (w.right⁻¹⁻¹ • root H) = _
  rw [inv_inv]

theorem qb (H : Subgroup G) {K : Subgroup (q4 H)}
    (hK : q3 H ≤ K) {w : q4 H} (hw : w ∈ K) (hm : w.right ∉ H) :
    (q5 H).ker ≤ K := by
  classical
  have hmove : w.right • root H ≠ root H := fun h => hm ((qd H _).1 h)
  intro v hv
  have hvright : v.right = 1 := hv
  
  let f : G ⧸ H → G := fun x => if x = root H then v.left (root H) else 1
  let b : q4 H := SemidirectProduct.inl f
  have hb : w⁻¹ * b * w ∈ q3 H := by
    rw [q7]
    constructor
    · have hright : (w⁻¹ * b * w).right = 1 := by simp [b]
      rw [hright]
      exact H.one_mem
    · change (w⁻¹ * SemidirectProduct.inl f * w : q4 H).left (root H) ∈ H
      have hf : f (w.right • root H) = 1 := if_neg hmove
      rw [qe, hf, mul_one, inv_mul_cancel]
      exact H.one_mem
  have hbK : b ∈ K := by
    have h := K.mul_mem (K.mul_mem hw (hK hb)) (K.inv_mem hw)
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using h
  have hrest : b⁻¹ * v ∈ q3 H := by
    rw [q7]
    constructor
    · have hright : (b⁻¹ * v).right = 1 := by simp [b, hvright]
      rw [hright]
      exact H.one_mem
    · have hleft : (b⁻¹ * v).left (root H) = 1 := by
        simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, b, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply, Pi.mul_apply]
        simp [f]
      rw [hleft]
      exact H.one_mem
  have h := K.mul_mem hbK (hK hrest)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h

theorem qa (H : Subgroup G) : (q3 H).map (q5 H) = H := by
  apply le_antisymm
  · rintro g ⟨w, hw, rfl⟩
    exact ((q7 H w).1 hw).1
  · intro g hg
    refine ⟨SemidirectProduct.inr g, (q7 H _).2 ⟨hg, H.one_mem⟩, rfl⟩

theorem q6 (H : Subgroup G) (hH : IsCoatom H)
    {K : Subgroup (q4 H)} (hK : q3 H ≤ K) (hn : ¬ K ≤ q1 H) : K = ⊤ := by
  obtain ⟨w, hw, hm⟩ := SetLike.not_le_iff_exists.mp hn
  have hker := qb H hK hw hm
  have hmap : H ≤ K.map (q5 H) := (qa H).ge.trans (Subgroup.map_mono hK)
  have htop : K.map (q5 H) = ⊤ := by
    rcases hH.le_iff.mp hmap with ht | he
    · exact ht
    · have hwm := Subgroup.mem_map_of_mem (q5 H) hw
      rw [he] at hwm
      exact (hm hwm).elim
  rw [← Subgroup.comap_map_eq_self hker, htop, Subgroup.comap_top]

theorem q2 (H : Subgroup G) :
    (q3 H).comap (q1 H).subtype = H.comap (q9 H) :=
  Subgroup.comap_map_eq_self_of_injective (q1 H).subtype_injective _

theorem qc (H : Subgroup G) (hH : IsCoatom H) : q3 H < q1 H := by
  refine lt_of_le_not_ge (Subgroup.map_subtype_le _) ?_
  intro h
  have ht : (H.comap (q9 H)) = ⊤ := by
    rw [← q2, Subgroup.comap_subtype, Subgroup.subgroupOf_eq_top]
    exact h
  exact (Subgroup.isCoatom_comap_of_surjective (q0 H) hH).1 ht

theorem q8 (H : Subgroup G) (hH : IsCoatom H)
    (K : Subgroup (q4 H)) (ha : q3 H < K) (hb : K < ⊤) : K = q1 H := by
  have hle : K ≤ q1 H :=
    not_not.mp fun hn => hb.ne (q6 H hH ha.le hn)
  have hmax : IsCoatom ((q3 H).comap (q1 H).subtype) := by
    rw [q2]
    exact Subgroup.isCoatom_comap_of_surjective (q0 H) hH
  have hsub : (q3 H).comap (q1 H).subtype < K.comap (q1 H).subtype := by
    refine lt_of_le_not_ge (Subgroup.comap_mono ha.le) ?_
    intro h
    apply ha.not_ge
    intro w hw
    exact h (x := ⟨w, hle hw⟩) hw
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp (hmax.lt_iff.mp hsub))

end OMA.MO157586Proof

open OMA.S_mo_157586 OMA.MO157586Proof

theorem OMA.solution : type_of% @OMA.S_mo_157586.main := by
  intro I hI
  let : Finite I.ambient := I.finite_ambient
  let J : Inclusion :=
    { ambient := GrpCat.of (q4 I.lower)
      finite_ambient := Finite.of_equiv _ SemidirectProduct.equivProd.symm
      lower := q3 I.lower }
  have hproj : Function.Surjective (q5 I.lower) := SemidirectProduct.rightHom_surjective
  have hupper : Relation.EqvGen quotientStep ({ J with lower := q1 I.lower } : Inclusion) I :=
    .rel _ _ ⟨q5 I.lower, hproj, I.lower.ker_le_comap _,
      Subgroup.map_comap_eq_self_of_surjective hproj I.lower⟩
  refine ⟨J, q1 I.lower, qc I.lower hI, ?_, ?_, ?_, hupper⟩
  · exact (Subgroup.isCoatom_comap_of_surjective hproj hI).lt_top
  · exact q8 I.lower hI
  · refine .trans _ I _ (.rel _ _ ?_) (.symm _ _ hupper)
    change ∃ φ : q1 I.lower →* I.ambient, Function.Surjective φ ∧
      φ.ker ≤ (q3 I.lower).comap (q1 I.lower).subtype ∧
      ((q3 I.lower).comap (q1 I.lower).subtype).map φ = I.lower
    refine ⟨q9 I.lower, q0 I.lower, ?_, ?_⟩
    · rw [q2]
      exact I.lower.ker_le_comap _
    · rw [q2]
      exact Subgroup.map_comap_eq_self_of_surjective (q0 I.lower) I.lower
