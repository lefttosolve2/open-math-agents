import OMAStatements.S_mo_509648

namespace MO509648

theorem finite_monoid_positive_idempotent_power {S : Type*} [Monoid S] [Finite S] (a : S) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  have main (i j : ℕ) (hij : i < j) (h : a ^ i = a ^ j) :
      ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
    let d := j - i
    have hd : 0 < d := Nat.sub_pos_of_lt hij
    have hid : i + d = j := Nat.add_sub_of_le hij.le
    have step (n : ℕ) (hn : i ≤ n) : a ^ (n + d) = a ^ n := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show i + t + d = (i + d) + t by omega, pow_add, hid, ← h, ← pow_add]
    have iter (n : ℕ) (hn : i ≤ n) (t : ℕ) : a ^ (n + t * d) = a ^ n := by
      induction t with
      | zero => simp
      | succ t ht =>
        rw [Nat.succ_mul, ← Nat.add_assoc, step _ (by omega), ht]
    let n := (i + 1) * d
    have hn : i ≤ n := by
      have hle := Nat.mul_le_mul_left (i + 1) (show 1 ≤ d by omega)
      simpa [n] using (Nat.le_trans (Nat.le_succ i) (by simpa using hle))
    refine ⟨n, Nat.mul_pos (Nat.succ_pos i) hd, ?_⟩
    change a ^ n * a ^ n = a ^ n
    rw [← pow_add]
    exact iter n hn (i + 1)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact main i j hij heq
  · exact main j i hji heq.symm

section Groups

variable {G U : Type*} [Group G] [Group U]

theorem no_fixed_point_off_base (P : Subgroup G)
    (hti : ∀ g ∉ P, P ⊓ P.map (MulAut.conj g).toMonoidHom = ⊥)
    {g u : G} (hg : g ∉ P) (hu : u ∈ P)
    (hfix : ((u * g : G) : G ⧸ P) = (g : G ⧸ P)) : u = 1 := by
  have hconj : g⁻¹ * u * g ∈ P := by
    have h := QuotientGroup.eq.mp hfix.symm
    simpa [mul_assoc] using h
  have hm : u ∈ P.map (MulAut.conj g).toMonoidHom := by
    refine ⟨g⁻¹ * u * g, hconj, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]
  have hh : u ∈ P ⊓ P.map (MulAut.conj g).toMonoidHom := ⟨hu, hm⟩
  rw [hti g hg] at hh
  exact Subgroup.mem_bot.mp hh

/-- A TI subgroup admits a left-coset section equivariant for its conjugation
action on the group and its left action on the coset space. -/
theorem exists_conjugation_coset_section (P : Subgroup G)
    (hti : ∀ g ∉ P, P ⊓ P.map (MulAut.conj g).toMonoidHom = ⊥) :
    ∃ s : (G ⧸ P) → G, (∀ c, (s c : G ⧸ P) = c) ∧
      ∀ (u : P) c, s (u • c) = (u : G) * s c * (u : G)⁻¹ := by
  classical
  let b : G ⧸ P := ((1 : G) : G ⧸ P)
  have hb (u : P) : u • b = b := by
    change ((↑u * 1 : G) : G ⧸ P) = ((1 : G) : G ⧸ P)
    simpa using QuotientGroup.mk_mul_of_mem (1 : G) u.2
  have hfree (c : G ⧸ P) (hc : c ≠ b) (u : P) (hu : u • c = c) : u = 1 := by
    have hnot : c.out ∉ P := by
      intro hg
      have he : b = (c.out : G ⧸ P) := QuotientGroup.eq.mpr (by simpa using hg)
      exact hc ((QuotientGroup.out_eq' c).symm.trans he.symm)
    apply Subtype.ext
    apply no_fixed_point_off_base P hti hnot u.2
    calc
      ((↑u * c.out : G) : G ⧸ P) = u • (c.out : G ⧸ P) := rfl
      _ = u • c := congrArg (u • ·) (QuotientGroup.out_eq' c)
      _ = c := hu
      _ = (c.out : G ⧸ P) := (QuotientGroup.out_eq' c).symm
  let o (c : G ⧸ P) : Quotient (MulAction.orbitRel P (G ⧸ P)) := Quotient.mk'' c
  let r (c : G ⧸ P) := (o c).out
  have hr (u : P) (c : G ⧸ P) : r (u • c) = r c := by
    have ho : o (u • c) = o c := Quotient.sound' (MulAction.mem_orbit c u)
    exact congrArg Quotient.out ho
  have hw (c : G ⧸ P) : ∃ u : P, u • r c = c := by
    have ho : o c = o (r c) := (Quotient.out_eq' (o c)).symm
    exact MulAction.mem_orbit_iff.mp (Quotient.exact' ho)
  choose u hu using hw
  let s (c : G ⧸ P) : G := if c = b then 1 else (u c : G) * (r c).out * (u c : G)⁻¹
  refine ⟨s, ?_, ?_⟩
  · intro c
    by_cases hc : c = b
    · simp [s, hc, b]
    · rw [show s c = (u c : G) * (r c).out * (u c : G)⁻¹ by simp [s, hc]]
      rw [QuotientGroup.mk_mul_of_mem _ (P.inv_mem (u c).2)]
      change u c • ((r c).out : G ⧸ P) = c
      rw [QuotientGroup.out_eq', hu]
  · intro v c
    by_cases hc : c = b
    · simp [hc, hb, s]
    · have hvc : v • c ≠ b := by
        intro he
        apply hc
        calc
          c = v⁻¹ • (v • c) := (inv_smul_smul v c).symm
          _ = b := by rw [he, hb]
      have hrc : r c ≠ b := by
        intro he
        exact hc ((hu c).symm.trans (by rw [he, hb]))
      have hv : u (v • c) • r c = (v * u c) • r c := by
        rw [← hr v c, hu, hr, mul_smul, hu]
      have heq : u (v • c) = v * u c := by
        have hfix : ((v * u c)⁻¹ * u (v • c)) • r c = r c := by
          rw [mul_smul, hv, inv_smul_smul]
        exact (inv_mul_eq_one.mp (hfree _ hrc ((v * u c)⁻¹ * u (v • c)) hfix)).symm
      rw [show s (v • c) = (u (v • c) : G) * (r (v • c)).out * (u (v • c) : G)⁻¹ by
        simp [s, hvc], show s c = (u c : G) * (r c).out * (u c : G)⁻¹ by simp [s, hc], hr, heq]
      simp [mul_assoc]

/-- The group-theoretic end of the modular argument, once its representation
has a p-group image and is faithful on the actual Sylow subgroup. -/
theorem complement_from_modular_image [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (f : G →* U) (hp : IsPGroup p f.range)
    (hfaithful : Set.InjOn f (P : Set G)) :
    f.ker.IsComplement' (P : Subgroup G) ∧ ¬ p ∣ Nat.card f.ker := by
  let Q := P.mapSurjective f.rangeRestrict_surjective
  have htop : Q.1 = ⊤ := by
    have hp' : IsPGroup p (⊤ : Subgroup f.range) :=
      hp.of_injective (⊤ : Subgroup f.range).subtype Subtype.coe_injective
    exact (Q.is_maximal' hp' le_top).symm
  have hc : Nat.card P = Nat.card f.range := by
    let ϕ : P → f.range := fun x => f.rangeRestrict x
    have hinj : Function.Injective ϕ := by
      intro x y hxy
      apply Subtype.ext
      exact hfaithful x.property y.property (congrArg Subtype.val hxy)
    have hsurj : Function.Surjective ϕ := by
      intro y
      have hy : y ∈ Q.1 := by simp [htop]
      change y ∈ (P : Subgroup G).map f.rangeRestrict at hy
      obtain ⟨x, hx, he⟩ := hy
      exact ⟨⟨x, hx⟩, he⟩
    exact Nat.card_congr (Equiv.ofBijective ϕ ⟨hinj, hsurj⟩)
  have hcard := f.ker.card_mul_index
  rw [Subgroup.index_ker, ← hc] at hcard
  have hd : Disjoint f.ker (P : Subgroup G) := by
    apply disjoint_iff_inf_le.mpr
    intro x hx
    have hx1 : f x = 1 := hx.1
    have h : x = 1 := hfaithful hx.2 P.one_mem (hx1.trans f.map_one.symm)
    simp [h]
  have hh := Subgroup.isComplement'_of_card_mul_and_disjoint hcard hd
  refine ⟨hh, ?_⟩
  rw [← hh.index_eq_card]
  exact P.not_dvd_index

end Groups

section Units

variable {A : Type*} [Ring A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem unipotent_unit_power (u : Aˣ) (hu : IsNilpotent ((u : A) - 1)) :
    ∃ n : ℕ, u ^ p ^ n = 1 := by
  obtain ⟨n, hn⟩ := hu
  have hle : n ≤ p ^ n := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le n)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have hz : ((u : A) - 1) ^ p ^ n = 0 := by
    rw [hm, pow_add, hn, zero_mul]
  refine ⟨n, Units.ext ?_⟩
  change (u : A) ^ p ^ n = 1
  conv_lhs => rw [← sub_add_cancel (u : A) 1]
  rw [add_pow_char_pow_of_commute _ _ (Commute.one_right _), hz, one_pow, zero_add]

theorem unipotent_subgroup_isPGroup {H : Subgroup Aˣ}
    (h : ∀ u ∈ H, IsNilpotent ((u : A) - 1)) : IsPGroup p H := by
  intro u
  obtain ⟨n, hn⟩ := unipotent_unit_power (p := p) u.val (h u.val u.property)
  exact ⟨n, Subtype.ext hn⟩

end Units

section CosetModule

open MonoidAlgebra

variable (k : Type*) [Field k] {G : Type*} [Group G]

/-- The canonical group-linear map onto the actual left-coset permutation
module. Its underlying linear map sends the basis vector of `g` to that of `gP`. -/
noncomputable def cosetProjection (P : Subgroup G) :
    (Representation.leftRegular k G).IntertwiningMap
      (Representation.ofMulAction k G (G ⧸ P)) :=
  (mapDomainLinearMap k k ((↑) : G → G ⧸ P)).intertwiningMap_of_isIntertwiningMap _ _
    fun g x => by
      induction x using induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single h a => simp

theorem cosetProjection_surjective (P : Subgroup G) :
    Function.Surjective (cosetProjection k P) := by
  intro x
  induction x using induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by simp [hu, hv]⟩
  | single c a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact ⟨single g a, by simp [cosetProjection]⟩

private def rightSubgroupAction (P : Subgroup G) : MulAction P G where
  smul u g := g * (u : G)⁻¹
  one_smul g := by
    change g * (↑(1 : P) : G)⁻¹ = g
    simp
  mul_smul u v g := by
    change g * (↑(u * v) : G)⁻¹ = (g * (v : G)⁻¹) * (u : G)⁻¹
    simp [mul_assoc]

/-- Right multiplication by inverses of elements of `P`, written as a left action. -/
noncomputable def rightSubgroupRegular (P : Subgroup G) : Representation k P k[G] :=
  @Representation.ofMulAction k _ P _ G (rightSubgroupAction P)

@[simp] theorem rightSubgroupRegular_single (P : Subgroup G) (u : P) (g : G) (a : k) :
    rightSubgroupRegular k P u (single g a) = single (g * (u : G)⁻¹) a := by
  exact @Representation.ofMulAction_single k _ P _ G (rightSubgroupAction P) u g a

end CosetModule

section ModularIdempotent

open MonoidAlgebra

variable {k G : Type*} [Field k] [Finite k] [Group G] [Finite G]

/-- The upstairs idempotent in the actual group algebra. Its image under the
canonical map is the normalized coset sum, and it commutes with the subgroup. -/
theorem exists_coset_projector_idempotent (P : Subgroup G) [Fintype (G ⧸ P)]
    (hti : ∀ g ∉ P, P ⊓ P.map (MulAut.conj g).toMonoidHom = ⊥)
    (hindex : (Fintype.card (G ⧸ P) : k) ≠ 0) :
    ∃ e : k[G], IsIdempotentElem e ∧ (∀ u : P, Commute (single (u : G) (1 : k)) e) ∧
      (∀ g : G, cosetProjection k P (single g 1 * e) =
        (Fintype.card (G ⧸ P) : k)⁻¹ • ∑ c : G ⧸ P, single c 1) := by
  classical
  obtain ⟨s, hs, hconj⟩ := exists_conjugation_coset_section P hti
  let d : k := Fintype.card (G ⧸ P)
  let x : k[G] := d⁻¹ • ∑ c : G ⧸ P, single (s c) 1
  let w : k[G ⧸ P] := d⁻¹ • ∑ c : G ⧸ P, single c 1
  let aug : k[G] →ₐ[k] k := MonoidAlgebra.lift k k G 1
  have ha (g : G) (a : k) : aug (single g a) = a := by
    change MonoidAlgebra.lift k k G 1 (single g a) = a
    simp
  have hax : aug x = 1 := by
    simp only [x, map_smul, map_sum, ha, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hindex
  have hproj (g : G) (a : k) : cosetProjection k P (single g a) = single (g : G ⧸ P) a := by
    simp [cosetProjection]
  have hsingle (g : G) : cosetProjection k P (single g 1 * x) = w := by
    let perm : (G ⧸ P) ≃ (G ⧸ P) :=
      ⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩
    have hc (c : G ⧸ P) : ((g * s c : G) : G ⧸ P) = g • c := by
      change (↑(g • s c) : G ⧸ P) = g • c
      rw [← MulAction.Quotient.smul_coe, hs]
    simp only [x, w, Algebra.mul_smul_comm, Finset.mul_sum, map_smul, map_sum,
      single_mul_single, one_mul, hproj, hc]
    exact congrArg (d⁻¹ • ·) (perm.sum_comp (fun c => single c (1 : k)))
  have hproj_mul (z : k[G]) : cosetProjection k P (z * x) = aug z • w := by
    induction z using induction_linear with
    | zero => simp
    | add z t hz ht => simp [add_mul, add_smul, hz, ht]
    | single g a =>
      have he : single g a = a • (single g (1 : k)) := by simp
      calc
        cosetProjection k P (single g a * x) = a • cosetProjection k P (single g 1 * x) := by
          rw [he, Algebra.smul_mul_assoc, map_smul]
        _ = aug (single g a) • w := by rw [hsingle, ha]
  have hcomm (u : P) : Commute (single (u : G) (1 : k)) x := by
    change single (u : G) 1 * x = x * single (u : G) 1
    let perm : (G ⧸ P) ≃ (G ⧸ P) :=
      ⟨(u • ·), (u⁻¹ • ·), inv_smul_smul u, smul_inv_smul u⟩
    simp only [x, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      single_mul_single, mul_one]
    congr 1
    calc
      (∑ c : G ⧸ P, single ((u : G) * s c) (1 : k)) =
          ∑ c : G ⧸ P, single (s (u • c) * (u : G)) (1 : k) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hconj, inv_mul_cancel_right]
      _ = ∑ c : G ⧸ P, single (s c * (u : G)) (1 : k) :=
        perm.sum_comp (fun c => single (s c * (u : G)) (1 : k))
  letI : Finite k[G] := Finite.of_injective
    (fun z : k[G] => (z.coeff : G → k)) (fun z t h => by ext c; exact congrFun h c)
  obtain ⟨n, hn, he⟩ := finite_monoid_positive_idempotent_power x
  refine ⟨x ^ n, he, fun u => (hcomm u).pow_right n, ?_⟩
  intro g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change cosetProjection k P (single g 1 * x ^ (m + 1)) = w
  rw [pow_succ, ← mul_assoc, hproj_mul, map_mul, map_pow, ha, hax, one_pow, mul_one, one_smul]

end ModularIdempotent

section NormBridge

open MonoidAlgebra

variable {k G : Type*} [Field k] [Group G] [Finite G]

private noncomputable def coeffFun (k H : Type*) [Field k] [Finite H] : k[H] ≃ₗ[k] (H → k) :=
  (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k H)

/-- Pull coefficients on left cosets back to coefficients on the group. -/
noncomputable def cosetPull (P : Subgroup G) : k[G ⧸ P] →ₗ[k] k[G] :=
  (coeffFun k G).symm.toLinearMap.comp
    ((LinearMap.pi fun g : G => LinearMap.proj (g : G ⧸ P)).comp (coeffFun k (G ⧸ P)).toLinearMap)

@[simp] theorem cosetPull_coeff (P : Subgroup G) (x : k[G ⧸ P]) (g : G) :
    (cosetPull P x).coeff g = x.coeff (g : G ⧸ P) :=
  congrFun ((coeffFun k G).apply_symm_apply (fun h : G => x.coeff (h : G ⧸ P))) g

/-- The canonical projection followed by coset pullback is multiplication
by the subgroup norm in the group algebra. -/
theorem cosetPull_projection (P : Subgroup G) [Fintype P] (x : k[G]) :
    cosetPull P (cosetProjection k P x) = x * ∑ u : P, single (u : G) (1 : k) := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, ← hx, ← hy]
  | single g a =>
    ext h
    simp only [cosetPull_coeff, cosetProjection, LinearMap.toIntertwiningMap, mapDomainLinearMap_single,
      Finset.mul_sum, single_mul_single, mul_one, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hh : g⁻¹ * h ∈ P
    · let u : P := ⟨g⁻¹ * h, hh⟩
      have hu : g * (u : G) = h := by simp [u]
      have hq : (g : G ⧸ P) = h := QuotientGroup.eq.mpr hh
      rw [Finset.sum_eq_single u, hu, hq]
      · simp
      · intro v _ huv
        have hne : g * (v : G) ≠ h := by
          intro he
          apply huv
          exact Subtype.ext (mul_left_cancel (he.trans hu.symm))
        change (Finsupp.single (g * (v : G)) a) h = 0
        rw [Finsupp.single_apply, if_neg hne]
      · simp
    · have hq : (g : G ⧸ P) ≠ h := fun he => hh (QuotientGroup.eq.mp he)
      rw [Finset.sum_eq_zero]
      · change (Finsupp.single (g : G ⧸ P) a) (h : G ⧸ P) = 0
        rw [Finsupp.single_apply, if_neg hq]
      · intro u _
        have hne : g * (u : G) ≠ h := by
          intro he
          apply hh
          simp [← he, u.2]
        change (Finsupp.single (g * (u : G)) a) h = 0
        rw [Finsupp.single_apply, if_neg hne]

theorem rightSubgroupRegular_apply (P : Subgroup G) (u : P) (x : k[G]) :
    rightSubgroupRegular k P u x = x * single ((u : G)⁻¹) 1 := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [add_mul, hx, hy]
  | single g a => simp

/-- Right-invariant group algebra elements are pulled back from actual cosets. -/
theorem exists_cosetPull_of_right_fixed (P : Subgroup G) (x : k[G])
    (hx : ∀ u : P, rightSubgroupRegular k P u x = x) :
    ∃ z : k[G ⧸ P], cosetPull P z = x := by
  refine ⟨(coeffFun k (G ⧸ P)).symm (fun c => x.coeff c.out), ?_⟩
  ext g
  rw [cosetPull_coeff]
  change ((coeffFun k (G ⧸ P)) ((coeffFun k (G ⧸ P)).symm (fun c => x.coeff c.out)))
    (g : G ⧸ P) = x.coeff g
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul P g
  have he := congrArg (fun y : k[G] => y.coeff g) (hx u)
  rw [hu]
  simpa [rightSubgroupRegular_apply] using he

end NormBridge

section FixedVectors

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
  {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  [AddCommGroup W] [Module (ZMod p) W]

/-- Every nonzero invariant kernel of a linear map over the prime field has
a nonzero fixed vector under a p-group. -/
theorem injective_of_injective_on_fixed (hP : IsPGroup p P)
    (ρ : Representation (ZMod p) P V) (σ : Representation (ZMod p) P W)
    (f : ρ.IntertwiningMap σ)
    (hfixed : ∀ v, f v = 0 → (∀ g, ρ g v = v) → v = 0) : Function.Injective f := by
  let K := LinearMap.ker f.toLinearMap
  have hK (g : P) (v : K) : ρ g (v : V) ∈ K := by
    change f (ρ g (v : V)) = 0
    have hv : f (v : V) = 0 := v.property
    rw [f.isIntertwining, hv, map_zero]
  letI : MulAction P K :=
    { smul := fun g v => ⟨ρ g (v : V), hK g v⟩
      one_smul := fun v => Subtype.ext (by change ρ 1 (v : V) = v; simp)
      mul_smul := fun g h v => Subtype.ext (by
        change ρ (g * h) (v : V) = ρ g (ρ h (v : V))
        rw [ρ.map_mul]
        rfl) }
  have hz : (0 : K) ∈ MulAction.fixedPoints P K := by
    intro g
    exact Subtype.ext (map_zero (ρ g))
  by_cases hsub : Subsingleton K
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    have hzero : x = 0 := congrArg Subtype.val (hsub.elim (⟨x, hx⟩ : K) 0)
    simp [hzero]
  · letI : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    have hcard : Nat.card K = p ^ Module.finrank (ZMod p) K := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    have hdiv : p ∣ Nat.card K := by
      rw [hcard]
      exact dvd_pow_self _ (Module.finrank_pos (R := ZMod p) (M := K)).ne'
    obtain ⟨v, hv, hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hdiv hz
    have hvz : (v : V) = 0 := hfixed (v : V) v.property fun g =>
      congrArg Subtype.val (hv g)
    exact (hne (Subtype.ext hvz.symm)).elim

/-- An equivariant endomorphism killing the fixed vectors is nilpotent. -/
theorem nilpotent_of_zero_on_fixed (hP : IsPGroup p P) (ρ : Representation (ZMod p) P V)
    (f : ρ.IntertwiningMap ρ) (hf : ∀ v, (∀ g, ρ g v = v) → f v = 0) : IsNilpotent f := by
  letI : Finite (ρ.IntertwiningMap ρ) := Finite.of_injective
    (fun a : ρ.IntertwiningMap ρ => (a : V → V)) (Representation.IntertwiningMap.toFun_injective ρ ρ)
  obtain ⟨n, hn, he⟩ := finite_monoid_positive_idempotent_power f
  have hpow (v : V) (hv : ∀ g, ρ g v = v) : (f ^ n) v = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ, Representation.IntertwiningMap.mul_apply, hf v hv, map_zero]
  let F : ρ.IntertwiningMap ρ := 1 - f ^ n
  have hi : Function.Injective F := injective_of_injective_on_fixed hP ρ ρ F (by
    intro v hv hfix
    change v - (f ^ n) v = 0 at hv
    simpa [hpow v hfix] using hv)
  refine ⟨n, Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  change (f ^ n) v = 0
  apply hi
  have he' : (f ^ n) ((f ^ n) v) = (f ^ n) v := DFunLike.congr_fun he v
  rw [map_zero]
  change (f ^ n) v - (f ^ n) ((f ^ n) v) = 0
  rw [he', sub_self]

end FixedVectors

section ConcludingModule

variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V] [Nontrivial V]

/-- A representation commuting with the right Sylow action yields the
normal complement once its action on fixed vectors and its faithfulness
on the Sylow subgroup have been established. -/
theorem complement_from_fixed_module (P : Sylow p G)
    (ρ : Representation (ZMod p) P V) (σ : Representation (ZMod p) G V)
    (hcomm : ∀ u g v, σ g (ρ u v) = ρ u (σ g v))
    (hfixed : ∀ g v, (∀ u, ρ u v = v) → σ g v = v)
    (hfaithful : Set.InjOn σ (P : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' P.1 ∧ ¬p ∣ Nat.card N := by
  letI : CharP (Module.End (ZMod p) V) p := charP_of_injective_algebraMap' (ZMod p) p
  let f := σ.asGroupHom
  refine ⟨f.ker, inferInstance, complement_from_modular_image P f ?_ ?_⟩
  · apply unipotent_subgroup_isPGroup
    intro x hx
    obtain ⟨g, rfl⟩ := hx
    change IsNilpotent (σ g - 1)
    let z : ρ.IntertwiningMap ρ := (σ g - 1).intertwiningMap_of_isIntertwiningMap ρ ρ (by
      intro u v
      change σ g (ρ u v) - ρ u v = ρ u (σ g v - v)
      rw [map_sub, hcomm])
    obtain ⟨n, hn⟩ := nilpotent_of_zero_on_fixed P.isPGroup' ρ z (by
      intro v hv
      change σ g v - v = 0
      rw [hfixed g v hv, sub_self])
    have hpow (n : ℕ) : (z ^ n).toLinearMap = (σ g - 1) ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Representation.IntertwiningMap.coe_mul, ih, pow_succ]; rfl
    exact ⟨n, (hpow n).symm.trans (congrArg Representation.IntertwiningMap.toLinearMap hn)⟩
  · intro x hx y hy hxy
    exact hfaithful hx hy (congrArg Units.val hxy)

end ConcludingModule

section Main

open MonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

private theorem normCoeff {k X : Type*} [Field k] [Fintype X] (x : X) :
    ((∑ y : X, single y (1 : k)) : k[X]).coeff x = 1 := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]

/-- Character-free modular proof of the normal-complement conclusion for a
Sylow subgroup with trivial intersection with its outside conjugates. -/
theorem normal_complement_of_ti (P : Sylow p G)
    (hti : ∀ g ∉ (P : Subgroup G),
      (P : Subgroup G) ⊓ (P : Subgroup G).map (MulAut.conj g).toMonoidHom = ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' P.1 ∧ ¬p ∣ Nat.card N := by
  classical
  let k := ZMod p
  let H : Subgroup G := P.1
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let d : k := Fintype.card (G ⧸ H)
  have hd : d ≠ 0 := by
    change (↑(Fintype.card (G ⧸ H)) : ZMod p) ≠ 0
    intro h
    apply P.not_dvd_index
    rw [Subgroup.index, Nat.card_eq_fintype_card]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  let A := k[H]
  let B := k[G]
  let NP : B := ∑ u : H, single (u : G) 1
  let NG : B := ∑ g : G, single g 1
  let W : k[G ⧸ H] := d⁻¹ • ∑ c : G ⧸ H, single c 1
  let π := cosetProjection k H
  obtain ⟨e, he, hcomm, hproject⟩ := exists_coset_projector_idempotent (k := k) H hti hd
  have he' : e * e = e := he
  have hNPe : NP * e = e * NP := by
    change (∑ u : H, single (u : G) (1 : k)) * e = e * ∑ u : H, single (u : G) 1
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => (hcomm u).eq
  have hπ (z : B) : π (z * e) = (MonoidAlgebra.lift k k G 1 z) • W := by
    induction z using induction_linear with
    | zero => simp
    | add z t hz ht => simp [add_mul, add_smul, hz, ht]
    | single g a =>
      have ha : MonoidAlgebra.lift k k G 1 (single g a) = a := by simp
      have hs : single g a = a • (single g (1 : k)) := by simp
      rw [ha, hs, Algebra.smul_mul_assoc, map_smul]
      exact congrArg (a • ·) (hproject g)
  have hπe : π e = W := by
    have h := hproject (1 : G)
    rwa [← MonoidAlgebra.one_def, one_mul] at h
  have hW : cosetPull H W = d⁻¹ • NG := by
    ext g
    have h1 : ((∑ c : G ⧸ H, single c (1 : k)) : k[G ⧸ H]).coeff (g : G ⧸ H) = 1 :=
      normCoeff (g : G ⧸ H)
    have h2 : NG.coeff g = 1 := normCoeff g
    rw [cosetPull_coeff]
    change d⁻¹ • (((∑ c : G ⧸ H, single c (1 : k)) : k[G ⧸ H]).coeff (g : G ⧸ H)) =
      d⁻¹ • NG.coeff g
    rw [h1, h2]
  have hNe : NP * e = d⁻¹ • NG := by
    rw [hNPe, ← cosetPull_projection H e, hπe, hW]
  have hNG : NG ≠ 0 := by
    intro hz
    have h := congrArg (fun v : B => v.coeff (1 : G)) hz
    have h1 : NG.coeff (1 : G) = 1 := normCoeff (1 : G)
    change NG.coeff (1 : G) = 0 at h
    rw [h1] at h
    exact one_ne_zero h
  have hNGe : NG * e = NG := by
    have hh : (d⁻¹ • NG) * e = d⁻¹ • NG := by
      rw [← hNe, mul_assoc, he']
    have hh' := congrArg (d • ·) hh
    simpa [Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ hd] using hh'
  have hNG_left (g : G) : single g (1 : k) * NG = NG := by
    simp only [NG, Finset.mul_sum, single_mul_single, mul_one]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun t => single t (1 : k))
  let R := rightSubgroupRegular k H
  let L := Representation.leftRegular k G
  have hL (g : G) (v : B) : L g v = single g 1 * v := by
    simpa [L] using Representation.asAlgebraHom_ofMulAction_smul_eq_mul (single g (1 : k)) v
  let M : Submodule k B := LinearMap.ker (LinearMap.mulRight k e - LinearMap.id)
  have hmem (v : B) : v ∈ M ↔ v * e = v := sub_eq_zero
  let ML : Subrepresentation L := ⟨M, fun g v hv => by
    rw [hmem, hL, mul_assoc, (hmem v).mp hv]⟩
  let MR : Subrepresentation R := ⟨M, fun u v hv => by
    have hc : single ((u : G)⁻¹) 1 * e = e * single ((u : G)⁻¹) 1 := by
      simpa only [Subgroup.coe_inv] using (hcomm u⁻¹).eq
    rw [hmem, rightSubgroupRegular_apply, mul_assoc, hc, ← mul_assoc, (hmem v).mp hv]⟩
  let σ : Representation k G M := ML.toRepresentation
  let ρ : Representation k H M := MR.toRepresentation
  have hσ (g : G) (v : M) : (σ g v : B) = single g 1 * (v : B) := hL g v
  have hρ (u : H) (v : M) : (ρ u v : B) = (v : B) * single ((u : G)⁻¹) 1 :=
    rightSubgroupRegular_apply H u (v : B)
  letI : Finite B := Finite.of_injective
    (fun v : B => (v.coeff : G → k)) (fun u v h => by ext g; exact congrFun h g)
  letI : Nontrivial M := ⟨⟨⟨NG, (hmem NG).mpr hNGe⟩, 0, fun h => hNG (congrArg Subtype.val h)⟩⟩
  have hleftFixed (g : G) (v : M) (hv : ∀ u : H, ρ u v = v) : σ g v = v := by
    have hright (u : H) : R u (v : B) = v := congrArg Subtype.val (hv u)
    obtain ⟨c, hc⟩ := exists_cosetPull_of_right_fixed H (v : B) hright
    obtain ⟨t, ht⟩ := cosetProjection_surjective k H c
    have hvt : (v : B) = t * NP := by
      rw [← hc, ← ht, cosetPull_projection]
    have hformula : (v : B) = ((MonoidAlgebra.lift k k G 1 t) * d⁻¹) • NG := by
      calc
        (v : B) = (v : B) * e := ((hmem v).mp v.property).symm
        _ = (t * e) * NP := by rw [hvt, mul_assoc, hNPe, ← mul_assoc]
        _ = _ := by rw [← cosetPull_projection H (t * e), hπ, map_smul, hW, smul_smul]
    apply Subtype.ext
    rw [hσ, hformula, Algebra.mul_smul_comm, hNG_left]
  let F : A →ₗ[k] B := (LinearMap.mulRight k e).comp (mapDomainLinearMap k k H.subtype)
  have hF (g : H) (a : k) : F (single g a) = single (g : G) a * e := by
    change (mapDomainLinearMap k k H.subtype (single g a)) * e = _
    rw [mapDomainLinearMap_single]
    rfl
  let L₀ := Representation.leftRegular k H
  let F' : L₀.IntertwiningMap (L.comp H.subtype) := F.intertwiningMap_of_isIntertwiningMap _ _ (by
    intro u v
    induction v using induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single a r =>
      change F (Representation.leftRegular k H u (single a r)) = L (u : G) (F (single a r))
      rw [Representation.ofMulAction_single, hF, hF, hL, ← mul_assoc, single_mul_single]
      simp [smul_eq_mul])
  have hinj : Function.Injective F' := by
    letI : Finite A := Finite.of_injective
      (fun v : A => (v.coeff : H → k)) (fun u v h => by ext g; exact congrFun h g)
    apply injective_of_injective_on_fixed P.isPGroup'
    intro v hv hfix
    let nH : A := ∑ u : H, single u 1
    have hform : v = v.coeff 1 • nH := by
      ext g
      have h : v.coeff 1 = v.coeff g := by
        have he := congrArg (fun z : A => z.coeff g) (hfix g)
        change (Representation.ofMulAction k H H g v).coeff g = v.coeff g at he
        rwa [Representation.coeff_ofMulAction, smul_eq_mul, inv_mul_cancel] at he
      have hN : nH.coeff g = 1 := normCoeff g
      rw [← h, MonoidAlgebra.coeff_smul_apply, hN, smul_eq_mul, mul_one]
    have hnH : F nH = d⁻¹ • NG := by
      simp only [nH, map_sum, hF, ← Finset.sum_mul]
      exact hNe
    have hz : v.coeff 1 = 0 := by
      change F v = 0 at hv
      rw [hform, map_smul, hnH, smul_smul] at hv
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hv).resolve_right hNG)).resolve_right (inv_ne_zero hd)
    rw [hform, hz, zero_smul]
  have faithful : Set.InjOn σ (P : Set G) := by
    intro g hg t ht hgt
    let b : M := ⟨e, (hmem e).mpr he'⟩
    have heq : σ g b = σ t b := DFunLike.congr_fun hgt b
    have hE := congrArg Subtype.val heq
    rw [hσ, hσ] at hE
    have hU : (single (⟨g, hg⟩ : H) (1 : k)) = single (⟨t, ht⟩ : H) 1 := by
      apply hinj
      change F (single (⟨g, hg⟩ : H) 1) = F (single (⟨t, ht⟩ : H) 1)
      simpa only [hF] using hE
    by_contra hne
    have hn : (⟨t, ht⟩ : H) ≠ ⟨g, hg⟩ := fun h => hne (congrArg Subtype.val h).symm
    have heq' := congrArg (fun z : A => z.coeff (⟨g, hg⟩ : H)) hU
    simpa [MonoidAlgebra.coeff_single, Finsupp.single_apply, hn] using heq'
  apply complement_from_fixed_module P ρ σ ?_ hleftFixed faithful
  intro u g v
  apply Subtype.ext
  rw [hσ, hρ, hρ, hσ, mul_assoc]

end Main

end MO509648

theorem OMA.solution : type_of% @OMA.S_mo_509648.main :=
  @MO509648.normal_complement_of_ti
