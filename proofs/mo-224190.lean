import OMAStatements.S_mo_224190

namespace OMA.S_mo_224190

private theorem braid_relation : a ^ 2 = b ^ 3 := by
  change (PresentedGroup.mk braidRels genA) ^ 2 = (PresentedGroup.mk braidRels genB) ^ 3
  rw [← map_pow (PresentedGroup.mk braidRels) genA 2, ← map_pow (PresentedGroup.mk braidRels) genB 3]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (by simp [braidRels])

private theorem s_sq : s ^ 2 = 1 := by
  change (PresentedGroup.mk modRels genA) ^ 2 = 1
  rw [← map_pow (PresentedGroup.mk modRels) genA 2]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private theorem t_cube : t ^ 3 = 1 := by
  change (PresentedGroup.mk modRels genB) ^ 3 = 1
  rw [← map_pow (PresentedGroup.mk modRels) genB 3]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private theorem project_a : project a = s := by simp [project]
private theorem project_b : project b = t := by simp [project]

private def fromBraid {E : Type*} [Group E] (x y : E) (h : x ^ 2 = y ^ 3) : Braid3 →* E :=
  PresentedGroup.toGroup (f := fun k : Bool => if k then y else x) (by
    intro r hr
    have er : r = genA ^ 2 * (genB ^ 3)⁻¹ := Set.mem_singleton_iff.mp hr
    subst r
    simp [h])

private theorem fromBraid_a {E : Type*} [Group E] (x y : E) (h : x ^ 2 = y ^ 3) :
    fromBraid x y h a = x := by simp [fromBraid]

private theorem fromBraid_b {E : Type*} [Group E] (x y : E) (h : x ^ 2 = y ^ 3) :
    fromBraid x y h b = y := by simp [fromBraid]

private def makeLift {E : Type*} [Group E] (q : E →* Modular)
    (x y : E) (hx : q x = s) (hy : q y = t) (hr : x ^ 2 = y ^ 3) : Lift q := by
  refine ⟨fromBraid x y hr, ?_⟩
  apply PresentedGroup.ext
  intro k
  cases k
  · change q (fromBraid x y hr a) = project a
    rw [fromBraid_a, hx, project_a]
  · change q (fromBraid x y hr b) = project b
    rw [fromBraid_b, hy, project_b]

private theorem square_central : a ^ 2 ∈ Subgroup.center Braid3 := by
  rw [Subgroup.mem_center_iff]
  intro x
  have h : x ∈ Subgroup.centralizer ({a ^ 2} : Set Braid3) := by
    apply PresentedGroup.generated_by
    intro k
    rw [Subgroup.mem_centralizer_singleton_iff]
    cases k
    · change Commute a (a ^ 2)
      exact (Commute.refl a).pow_right 2
    · change Commute b (a ^ 2)
      rw [braid_relation]
      exact (Commute.refl b).pow_right 3
  exact Subgroup.mem_centralizer_singleton_iff.mp h

private theorem extension : Function.Surjective project ∧ CentralKernel project := by
  constructor
  · intro x
    have h := PresentedGroup.generated_by _ project.range (fun k => by
      cases k
      · exact ⟨a, project_a⟩
      · exact ⟨b, project_b⟩) x
    exact h
  · intro z hz x
    let C := Subgroup.center Braid3
    let g : Braid3 →* (Braid3 ⧸ C) := QuotientGroup.mk' C
    have ha : (g a) ^ 2 = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr square_central
    have hb : (g b) ^ 3 = 1 := by
      rw [← map_pow, ← braid_relation, map_pow, ha]
    let m : Modular →* (Braid3 ⧸ C) :=
      PresentedGroup.toGroup (f := fun k : Bool => if k then g b else g a) (by
        intro r hr
        have er : r = genA ^ 2 ∨ r = genB ^ 3 := by simpa only [modRels, Set.mem_insert_iff, Set.mem_singleton_iff] using hr
        rcases er with rfl | rfl <;> simp [ha, hb])
    have hf : m.comp project = g := by
      apply PresentedGroup.ext
      intro k
      cases k
      · change m (project a) = g a
        rw [project_a]
        simp [m]
      · change m (project b) = g b
        rw [project_b]
        simp [m]
    have he : g z = 1 := by
      rw [← hf]
      change m (project z) = 1
      rw [hz, map_one]
    have hc : z ∈ C := (QuotientGroup.eq_one_iff _).mp he
    exact (Subgroup.mem_center_iff.mp hc x).symm

private theorem lift_generator {E : Type*} [Group E] {q : E →* Modular} (f : Lift q) :
    q (f.val a) = s ∧ q (f.val b) = t :=
  ⟨(DFunLike.congr_fun f.property a).trans project_a,
    (DFunLike.congr_fun f.property b).trans project_b⟩

private theorem lift_relation {E : Type*} [Group E] {q : E →* Modular} (f : Lift q) :
    (f.val a) ^ 2 = (f.val b) ^ 3 := by
  rw [← map_pow, ← map_pow, braid_relation]

private theorem lift_from_surjective {E : Type*} [Group E] (q : E →* Modular)
    (hs : Function.Surjective q) (hc : CentralKernel q) : Nonempty (Lift q) := by
  obtain ⟨x,hx⟩ := hs s
  obtain ⟨y,hy⟩ := hs t
  let d := x ^ 2 * (y ^ 3)⁻¹
  have hd : q d = 1 := by simp [d, hx, hy, s_sq, t_cube]
  have hxy : x ^ 2 = d * y ^ 3 := by simp [d, mul_assoc]
  have hh : (d * x) ^ 2 = (d * y) ^ 3 := by
    rw [(hc d hd x).mul_pow, (hc d hd y).mul_pow, hxy]
    group
  exact ⟨makeLift q (d*x) (d*y) (by simp [hd, hx]) (by simp [hd, hy]) hh⟩

private theorem describe_lift {E : Type*} [Group E] (q : E →* Modular) (hc : CentralKernel q)
    (f g : Lift q) : ∃! c : E,
      q c = 1 ∧ g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b := by
  let u := g.val a * (f.val a)⁻¹
  let v := g.val b * (f.val b)⁻¹
  have hu : q u = 1 := by simp [u, (lift_generator f).1, (lift_generator g).1]
  have hv : q v = 1 := by simp [v, (lift_generator f).2, (lift_generator g).2]
  have hua : g.val a = u * f.val a := by simp [u,mul_assoc]
  have hub : g.val b = v * f.val b := by simp [v,mul_assoc]
  have hh := lift_relation g
  rw [hua, hub, (hc u hu _).mul_pow, (hc v hv _).mul_pow, lift_relation f] at hh
  have huv : u ^ 2 = v ^ 3 := mul_right_cancel hh
  let c := u * v⁻¹
  have hc3 : c ^ 3 = u := by
    change (u * v⁻¹) ^ 3 = u
    rw [(hc u hu v).inv_right.mul_pow, inv_pow, ← huv]
    group
  have hc2 : c ^ 2 = v := by
    change (u * v⁻¹) ^ 2 = v
    rw [(hc u hu v).inv_right.mul_pow, inv_pow, huv]
    group
  refine ⟨c, ⟨by simp [c,hu,hv], by rw [hc3,hua], by rw [hc2,hub]⟩, ?_⟩
  intro z hz
  have hza : z ^ 3 = c ^ 3 := mul_right_cancel (hz.2.1.symm.trans (hua.trans (by rw [hc3])))
  have hzb : z ^ 2 = c ^ 2 := mul_right_cancel (hz.2.2.symm.trans (hub.trans (by rw [hc2])))
  calc
    z = z ^ 3 * (z ^ 2)⁻¹ := by group
    _ = c ^ 3 * (c ^ 2)⁻¹ := by rw [hza,hzb]
    _ = c := by group

private theorem twist_lift {E : Type*} [Group E] (q : E →* Modular) (hc : CentralKernel q)
    (f : Lift q) (c : E) (h : q c = 1) :
    ∃ g : Lift q, g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b := by
  have ha := lift_generator f
  have hh : (c ^ 3 * f.val a) ^ 2 = (c ^ 2 * f.val b) ^ 3 := by
    rw [((hc c h _).pow_left 3).mul_pow, ((hc c h _).pow_left 2).mul_pow,
      ← pow_mul, ← pow_mul, lift_relation f]
  refine ⟨makeLift q _ _ (by simp [h,ha.1]) (by simp [h,ha.2]) hh, ?_, ?_⟩
  · exact fromBraid_a _ _ hh
  · exact fromBraid_b _ _ hh

end OMA.S_mo_224190

open OMA.S_mo_224190 in
theorem OMA.solution : type_of% @OMA.S_mo_224190.main := by
  refine ⟨extension.1, extension.2, ?_⟩
  intro E _ q hs hc
  obtain ⟨f⟩ := lift_from_surjective q hs hc
  exact ⟨f, describe_lift q hc f, twist_lift q hc f⟩