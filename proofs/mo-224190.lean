import OMAStatements.S_mo_224190

/-!
# Universal Central Extension of the Modular Group by the 3-Strand Braid Group

We prove that the canonical projection `project : Braid3 →* Modular` from the 3-strand
braid group `⟨a, b | a^2 = b^3⟩` to the modular group `⟨s, t | s^2 = t^3 = 1⟩` is a
surjective central extension, and that for every surjective central extension
`q : E →* Modular`, there exists a lift `f : Braid3 →* E` such that all lifts of `project`
along `q` are uniquely parameterized by elements `c ∈ ker q` via
`a ↦ c^3 * f a` and `b ↦ c^2 * f b`.
-/

namespace OMA.S_mo_224190

private lemma a_sq_eq_b_cube : a ^ 2 = b ^ 3 := by
  have h : PresentedGroup.mk braidRels (genA ^ 2 * (genB ^ 3)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [braidRels])
  rw [map_mul, map_inv, map_pow, map_pow] at h
  exact mul_inv_eq_one.mp h

private lemma s_sq_eq_one : s ^ 2 = 1 := by
  change (PresentedGroup.mk modRels genA) ^ 2 = 1
  rw [← map_pow (PresentedGroup.mk modRels) genA 2]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private lemma t_cube_eq_one : t ^ 3 = 1 := by
  change (PresentedGroup.mk modRels genB) ^ 3 = 1
  rw [← map_pow (PresentedGroup.mk modRels) genB 3]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private lemma project_a : project a = s := by
  simp [project]

private lemma project_b : project b = t := by
  simp [project]

private lemma subgroup_eq_top_of_mem_of {R : Set (FreeGroup Bool)}
    (H : Subgroup (PresentedGroup R))
    (h0 : PresentedGroup.of false ∈ H) (h1 : PresentedGroup.of true ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine QuotientGroup.induction_on x fun w => ?_
  induction w using FreeGroup.induction_on with
  | C1 => exact H.one_mem
  | of k => cases k <;> assumption
  | inv_of k =>
    change (PresentedGroup.of k)⁻¹ ∈ H
    exact H.inv_mem (by cases k <;> assumption)
  | mul u v hu hv => exact H.mul_mem hu hv

private lemma hom_eq_of_bool {R : Set (FreeGroup Bool)} {G : Type*} [Group G]
    (f g : PresentedGroup R →* G)
    (h0 : f (PresentedGroup.of false) = g (PresentedGroup.of false))
    (h1 : f (PresentedGroup.of true) = g (PresentedGroup.of true)) : f = g := by
  ext k
  cases k <;> assumption

private lemma project_surjective : Function.Surjective project := by
  rw [← MonoidHom.range_eq_top]
  exact subgroup_eq_top_of_mem_of project.range ⟨a, project_a⟩ ⟨b, project_b⟩

private lemma a_sq_commute (x : Braid3) : Commute (a ^ 2) x := by
  have htop : Subgroup.centralizer ({a ^ 2} : Set Braid3) = ⊤ := by
    refine subgroup_eq_top_of_mem_of _ ?_ ?_
    · rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      exact (Commute.refl a).pow_left 2
    · rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      rw [a_sq_eq_b_cube]
      exact (Commute.refl b).pow_left 3
  have hx : x ∈ Subgroup.centralizer ({a ^ 2} : Set Braid3) := by rw [htop]; trivial
  exact Subgroup.mem_centralizer_iff.mp hx (a ^ 2) rfl

private lemma project_centralKernel : CentralKernel project := by
  let Z : Subgroup Braid3 := Subgroup.zpowers (a ^ 2)
  have hZ_comm : ∀ n ∈ Z, ∀ x : Braid3, Commute n x := by
    rintro n ⟨k, rfl⟩ x
    exact (a_sq_commute x).zpow_left k
  have hZ_normal : Z.Normal :=
    ⟨fun n hn g => by
      have hcomm : g * n = n * g := (hZ_comm n hn g).symm
      rw [hcomm, mul_inv_cancel_right]
      exact hn⟩
  let ψ : Modular →* Braid3 ⧸ Z :=
    PresentedGroup.toGroup
      (f := fun k : Bool => if k then QuotientGroup.mk b else QuotientGroup.mk a)
      (by
        intro r hr
        rcases hr with rfl | rfl
        · simp only [map_pow, FreeGroup.lift_apply_of, Bool.false_eq_true, ↓reduceIte]
          change QuotientGroup.mk (a ^ 2) = (1 : Braid3 ⧸ Z)
          exact (QuotientGroup.eq_one_iff (a ^ 2)).mpr (Subgroup.mem_zpowers (a ^ 2))
        · simp only [map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
          change QuotientGroup.mk (b ^ 3) = (1 : Braid3 ⧸ Z)
          rw [← a_sq_eq_b_cube]
          exact (QuotientGroup.eq_one_iff (a ^ 2)).mpr (Subgroup.mem_zpowers (a ^ 2)))
  have hcomp : ψ.comp project = QuotientGroup.mk' Z :=
    hom_eq_of_bool _ _ (by simp [ψ, project_a]) (by simp [ψ, project_b])
  intro z hz x
  have hz_mem : z ∈ Z := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z z = 1
    rw [← hcomp, MonoidHom.comp_apply, hz, map_one]
  exact hZ_comm z hz_mem x

private def mkLift {E : Type*} [Group E] (q : E →* Modular)
    (A B : E) (hA : q A = s) (hB : q B = t) (hrel : A ^ 2 = B ^ 3) : Lift q :=
  let f : Braid3 →* E :=
    PresentedGroup.toGroup (f := fun k : Bool => if k then B else A) (by
      intro r hr
      have er : r = genA ^ 2 * (genB ^ 3)⁻¹ := Set.mem_singleton_iff.mp hr
      subst r
      simp [hrel])
  ⟨f, hom_eq_of_bool (q.comp f) project (by simp [f, hA, project_a]) (by simp [f, hB, project_b])⟩

private lemma exists_lift {E : Type*} [Group E] (q : E →* Modular)
    (hq : Function.Surjective q) (hZ : CentralKernel q) : Nonempty (Lift q) := by
  obtain ⟨A₀, hA₀⟩ := hq s
  obtain ⟨B₀, hB₀⟩ := hq t
  let u : E := A₀ ^ 2
  let v : E := B₀ ^ 3
  let w : E := u⁻¹ * v
  have qu : q u = 1 := by simp [u, hA₀, s_sq_eq_one]
  have qv : q v = 1 := by simp [v, hB₀, t_cube_eq_one]
  have qw : q w = 1 := by simp [w, qu, qv]
  have hwA : Commute (w ^ 2) A₀ := (hZ w qw A₀).pow_left 2
  have hwB : Commute w B₀ := hZ w qw B₀
  have hwu : w * u = v := by
    have huv : Commute v u := hZ v qv u
    calc
      w * u = u⁻¹ * (v * u) := by simp [w, mul_assoc]
      _ = u⁻¹ * (u * v) := by rw [huv]
      _ = v := by simp
  have hrel : (w ^ 2 * A₀) ^ 2 = (w * B₀) ^ 3 := by
    calc
      (w ^ 2 * A₀) ^ 2 = (w ^ 2) ^ 2 * A₀ ^ 2 := hwA.mul_pow 2
      _ = w ^ 4 * u := by rw [← pow_mul]
      _ = w ^ 3 * (w * u) := by rw [pow_succ, mul_assoc]
      _ = w ^ 3 * B₀ ^ 3 := by rw [hwu]
      _ = (w * B₀) ^ 3 := (hwB.mul_pow 3).symm
  exact ⟨mkLift q (w ^ 2 * A₀) (w * B₀) (by simp [qw, hA₀]) (by simp [qw, hB₀]) hrel⟩

private lemma lift_unique_param {E : Type*} [Group E] (q : E →* Modular)
    (hZ : CentralKernel q) (f g : Lift q) :
    ∃! c : E, q c = 1 ∧ g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b := by
  let x : E := g.val a * (f.val a)⁻¹
  let y : E := g.val b * (f.val b)⁻¹
  have qga : q (g.val a) = s := by
    have h := congrFun (congrArg DFunLike.coe g.property) a
    simpa [project_a] using h
  have qfa : q (f.val a) = s := by
    have h := congrFun (congrArg DFunLike.coe f.property) a
    simpa [project_a] using h
  have qgb : q (g.val b) = t := by
    have h := congrFun (congrArg DFunLike.coe g.property) b
    simpa [project_b] using h
  have qfb : q (f.val b) = t := by
    have h := congrFun (congrArg DFunLike.coe f.property) b
    simpa [project_b] using h
  have qx : q x = 1 := by simp [x, qga, qfa]
  have qy : q y = 1 := by simp [y, qgb, qfb]
  have hga : g.val a = x * f.val a := by simp [x]
  have hgb : g.val b = y * f.val b := by simp [y]
  have hfa_fb : f.val a ^ 2 = f.val b ^ 3 := by
    rw [← map_pow, ← map_pow, a_sq_eq_b_cube]
  have hga_gb : g.val a ^ 2 = g.val b ^ 3 := by
    rw [← map_pow, ← map_pow, a_sq_eq_b_cube]
  have hxy : x ^ 2 = y ^ 3 := by
    apply mul_right_cancel (b := f.val a ^ 2)
    calc
      x ^ 2 * f.val a ^ 2 = (x * f.val a) ^ 2 := ((hZ x qx (f.val a)).mul_pow 2).symm
      _ = g.val a ^ 2 := by rw [← hga]
      _ = g.val b ^ 3 := hga_gb
      _ = (y * f.val b) ^ 3 := by rw [hgb]
      _ = y ^ 3 * f.val b ^ 3 := (hZ y qy (f.val b)).mul_pow 3
      _ = y ^ 3 * f.val a ^ 2 := by rw [hfa_fb]
  let c : E := x * y⁻¹
  have hcomm_xy : Commute x y⁻¹ := (hZ x qx y).inv_right
  have hc3 : c ^ 3 = x := by
    calc
      c ^ 3 = x ^ 3 * (y⁻¹) ^ 3 := hcomm_xy.mul_pow 3
      _ = x ^ 3 * (y ^ 3)⁻¹ := by rw [inv_pow]
      _ = x ^ 3 * (x ^ 2)⁻¹ := by rw [hxy]
      _ = (x * x ^ 2) * (x ^ 2)⁻¹ := by rw [pow_succ']
      _ = x := by simp
  have hc2 : c ^ 2 = y := by
    calc
      c ^ 2 = x ^ 2 * (y⁻¹) ^ 2 := hcomm_xy.mul_pow 2
      _ = y ^ 3 * (y ^ 2)⁻¹ := by rw [hxy, inv_pow]
      _ = (y * y ^ 2) * (y ^ 2)⁻¹ := by rw [pow_succ']
      _ = y := by simp
  refine ⟨c, ⟨by simp [c, qx, qy], by rw [hc3, hga], by rw [hc2, hgb]⟩, ?_⟩
  rintro c' ⟨_, hca, hcb⟩
  have hc'3 : c' ^ 3 = x := mul_right_cancel (b := f.val a) (by rw [← hca, hga])
  have hc'2 : c' ^ 2 = y := mul_right_cancel (b := f.val b) (by rw [← hcb, hgb])
  calc
    c' = (c' * c' ^ 2) * (c' ^ 2)⁻¹ := by simp
    _ = c' ^ 3 * (c' ^ 2)⁻¹ := by rw [← pow_succ']
    _ = c := by rw [hc'3, hc'2]

private lemma lift_of_ker {E : Type*} [Group E] (q : E →* Modular)
    (hZ : CentralKernel q) (f : Lift q) (c : E) (hc : q c = 1) :
    ∃ g : Lift q, g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b := by
  have qfa : q (f.val a) = s := by
    have h := congrFun (congrArg DFunLike.coe f.property) a
    simpa [project_a] using h
  have qfb : q (f.val b) = t := by
    have h := congrFun (congrArg DFunLike.coe f.property) b
    simpa [project_b] using h
  have hfa_fb : f.val a ^ 2 = f.val b ^ 3 := by
    rw [← map_pow, ← map_pow, a_sq_eq_b_cube]
  have hrel : (c ^ 3 * f.val a) ^ 2 = (c ^ 2 * f.val b) ^ 3 := by
    calc
      (c ^ 3 * f.val a) ^ 2 = (c ^ 3) ^ 2 * f.val a ^ 2 :=
        ((hZ c hc (f.val a)).pow_left 3).mul_pow 2
      _ = c ^ 6 * f.val b ^ 3 := by rw [← pow_mul, hfa_fb]
      _ = (c ^ 2) ^ 3 * f.val b ^ 3 := by rw [← pow_mul]
      _ = (c ^ 2 * f.val b) ^ 3 := (((hZ c hc (f.val b)).pow_left 2).mul_pow 3).symm
  refine ⟨mkLift q (c ^ 3 * f.val a) (c ^ 2 * f.val b) (by simp [hc, qfa]) (by simp [hc, qfb]) hrel,
    by simp [mkLift], by simp [mkLift]⟩

end OMA.S_mo_224190

theorem OMA.solution : type_of% @OMA.S_mo_224190.main := by
  refine ⟨OMA.S_mo_224190.project_surjective, OMA.S_mo_224190.project_centralKernel,
    fun E _ q hq hZ => ?_⟩
  obtain ⟨f⟩ := OMA.S_mo_224190.exists_lift q hq hZ
  exact ⟨f, fun g => OMA.S_mo_224190.lift_unique_param q hZ f g,
    fun c hc => OMA.S_mo_224190.lift_of_ker q hZ f c hc⟩
