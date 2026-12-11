import OMAStatements.S_mo_483478
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Mo483478Proof

open OMA.S_mo_483478

private lemma coeff_single_mul {R G : Type*} [CommRing R] [Group G]
    (g : G) (r : R) (a : MonoidAlgebra R G) (h : G) :
    (MonoidAlgebra.single g r * a).coeff h = r * a.coeff (g⁻¹ * h) := by
  induction a using MonoidAlgebra.induction_on with
  | of g' =>
    change (MonoidAlgebra.single g r * MonoidAlgebra.single g' (1 : R)).coeff h =
      r * (MonoidAlgebra.single g' (1 : R)).coeff (g⁻¹ * h)
    rw [MonoidAlgebra.single_mul_single, mul_one]
    change Finsupp.single (g * g') r h = r * Finsupp.single g' (1 : R) (g⁻¹ * h)
    by_cases heq : g * g' = h
    · have heq' : g' = g⁻¹ * h := eq_inv_mul_iff_mul_eq.mpr heq
      simp [heq']
    · have hne' : g' ≠ g⁻¹ * h := fun h' => heq (eq_inv_mul_iff_mul_eq.mp h')
      simp [heq, hne']
  | add a b ha hb =>
    rw [mul_add]
    change (MonoidAlgebra.single g r * a).coeff h + (MonoidAlgebra.single g r * b).coeff h =
      r * (a.coeff (g⁻¹ * h) + b.coeff (g⁻¹ * h))
    rw [ha, hb, mul_add]
  | smul c a ha =>
    rw [mul_smul_comm]
    change c * (MonoidAlgebra.single g r * a).coeff h = r * (c * a.coeff (g⁻¹ * h))
    rw [ha, mul_left_comm]

private lemma coeff_finset_sum {R G ι : Type*} [CommRing R] [Monoid G]
    (s : Finset ι) (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change (f a).coeff g + (∑ i ∈ s, f i).coeff g = (f a).coeff g + ∑ i ∈ s, (f i).coeff g
    rw [ih]

private lemma smul_eq_single_mul {R G : Type*} [CommRing R] [Monoid G]
    (r : R) (a : MonoidAlgebra R G) :
    r • a = MonoidAlgebra.single (1 : G) r * a := by
  rw [Algebra.smul_def]
  congr 1

/-! ### Part 1: Vanishing on Projective Modules -/

private lemma subsingleton_tateZero_of_surj {R G M : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (hsurj : ∀ m ∈ invariants R G M, ∃ y : M, normElement R G • y = m) :
    Subsingleton (tateZero R G M) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with | _ x =>
  induction b using QuotientAddGroup.induction_on with | _ y =>
  have hmem : ∀ z : invariants R G M,
      z ∈ (normRange R G M).comap (invariants R G M).subtype := fun z => hsurj z.1 z.2
  have hx0 : (QuotientAddGroup.mk x : tateZero R G M) = 0 :=
    (QuotientAddGroup.eq_zero_iff x).mpr (hmem x)
  have hy0 : (QuotientAddGroup.mk y : tateZero R G M) = 0 :=
    (QuotientAddGroup.eq_zero_iff y).mpr (hmem y)
  rw [hx0, hy0]

private lemma projective_tateZero_subsingleton (R G P : Type) [CommRing R] [Group G] [Fintype G]
    [AddCommGroup P] [Module (MonoidAlgebra R G) P]
    [hP : Module.Projective (MonoidAlgebra R G) P] :
    Subsingleton (tateZero R G P) := by
  classical
  refine subsingleton_tateZero_of_surj fun x hx => ?_
  obtain ⟨s, hs⟩ := hP
  let c : P →₀ MonoidAlgebra R G := s x
  have hc_inv : ∀ (g : G) (p : P), MonoidAlgebra.single g (1 : R) * c p = c p := by
    intro g p
    have hsmul : MonoidAlgebra.single g (1 : R) • c = c := by
      calc MonoidAlgebra.single g (1 : R) • s x
          = s (MonoidAlgebra.single g (1 : R) • x) := (map_smul s _ x).symm
        _ = s x := by rw [hx g]
    have hp := congrArg (fun f : P →₀ MonoidAlgebra R G => f p) hsmul
    simpa [c, smul_eq_mul] using hp
  have hcoeff : ∀ (p : P) (g : G), (c p).coeff g = (c p).coeff (1 : G) := by
    intro p g
    have h1 := congrArg (fun a : MonoidAlgebra R G => a.coeff g) (hc_inv g p)
    rw [coeff_single_mul, one_mul, inv_mul_cancel] at h1
    exact h1.symm
  let y₀ : P →₀ MonoidAlgebra R G :=
    { support := c.support
      toFun := fun p => MonoidAlgebra.single (1 : G) ((c p).coeff (1 : G))
      mem_support_toFun := fun p => by
        constructor
        · intro hp
          rw [Finsupp.mem_support_iff] at hp
          intro hzero
          apply hp
          ext g
          rw [hcoeff p g]
          have h0 : (c p).coeff (1 : G) = 0 := by
            have := congrArg (fun a : MonoidAlgebra R G => a.coeff (1 : G)) hzero
            simpa using this
          exact h0
        · intro hne
          rw [Finsupp.mem_support_iff]
          intro hcp0
          apply hne
          have hcz : (c p).coeff (1 : G) = 0 := by
            rw [hcp0]
            rfl
          rw [hcz]
          exact MonoidAlgebra.single_zero _ }
  have hnorm_y₀ : normElement R G • y₀ = c := by
    ext p g
    change (normElement R G * y₀ p).coeff g = (c p).coeff g
    dsimp [y₀, normElement]
    rw [Finset.sum_mul, coeff_finset_sum]
    have hterm : ∀ h : G,
        (MonoidAlgebra.single h (1 : R) * MonoidAlgebra.single (1 : G) ((c p).coeff (1 : G))).coeff g =
          if h = g then (c p).coeff (1 : G) else 0 := by
      intro h
      rw [MonoidAlgebra.single_mul_single, mul_one, one_mul]
      exact Finsupp.single_apply
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
    exact (hcoeff p g).symm
  refine ⟨Finsupp.linearCombination (MonoidAlgebra R G) id y₀, ?_⟩
  rw [← map_smul, hnorm_y₀]
  exact hs x

/-! ### Part 2: Vanishing on Injective Modules -/

private structure Coind (R G Q : Type) where
  toFun : G → Q


private lemma coind_ext {R G Q : Type} {f g : Coind R G Q}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h
private instance (R G Q : Type) [AddCommGroup Q] : AddCommGroup (Coind R G Q) where
  add f g := ⟨f.toFun + g.toFun⟩
  add_assoc f g h := coind_ext fun x => add_assoc _ _ _
  zero := ⟨0⟩
  zero_add f := coind_ext fun x => zero_add _
  add_zero f := coind_ext fun x => add_zero _
  neg f := ⟨-f.toFun⟩
  neg_add_cancel f := coind_ext fun x => neg_add_cancel _
  nsmul n f := ⟨n • f.toFun⟩
  nsmul_zero f := coind_ext fun x => zero_nsmul _
  nsmul_succ n f := coind_ext fun x => succ_nsmul _ _
  zsmul z f := ⟨z • f.toFun⟩
  zsmul_zero' f := coind_ext fun x => zero_zsmul _
  zsmul_succ' n f := coind_ext fun x => SubNegMonoid.zsmul_succ' n (f.toFun x)
  zsmul_neg' n f := coind_ext fun x => SubNegMonoid.zsmul_neg' n (f.toFun x)
  add_comm f g := coind_ext fun x => add_comm _ _

private noncomputable instance instModuleRCoind (R G Q : Type) [CommRing R] [Group G]
    [AddCommGroup Q] [Module (MonoidAlgebra R G) Q] : Module R (Coind R G Q) where
  smul r φ := ⟨fun h => MonoidAlgebra.single (1 : G) r • φ.toFun h⟩
  one_smul φ := by
    refine coind_ext fun h => ?_
    have h1 : (MonoidAlgebra.single (1 : G) (1 : R) : MonoidAlgebra R G) = 1 := rfl
    change MonoidAlgebra.single (1 : G) (1 : R) • φ.toFun h = φ.toFun h
    rw [h1, one_smul]
  mul_smul r s φ := by
    refine coind_ext fun h => ?_
    change MonoidAlgebra.single (1 : G) (r * s) • φ.toFun h =
      MonoidAlgebra.single (1 : G) r • (MonoidAlgebra.single (1 : G) s • φ.toFun h)
    have hm : MonoidAlgebra.single (1 : G) (r * s) =
        MonoidAlgebra.single (1 : G) r * MonoidAlgebra.single (1 : G) s := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hm, mul_smul]
  smul_zero r := coind_ext fun h => by change MonoidAlgebra.single (1 : G) r • (0 : Q) = 0; exact smul_zero _
  smul_add r φ ψ := by
    refine coind_ext fun h => ?_
    change MonoidAlgebra.single (1 : G) r • (φ.toFun h + ψ.toFun h) =
      MonoidAlgebra.single (1 : G) r • φ.toFun h + MonoidAlgebra.single (1 : G) r • ψ.toFun h
    exact smul_add _ _ _
  add_smul r s φ := by
    refine coind_ext fun h => ?_
    change MonoidAlgebra.single (1 : G) (r + s) • φ.toFun h =
      MonoidAlgebra.single (1 : G) r • φ.toFun h + MonoidAlgebra.single (1 : G) s • φ.toFun h
    have ha : MonoidAlgebra.single (1 : G) (r + s) =
        MonoidAlgebra.single (1 : G) r + MonoidAlgebra.single (1 : G) s := by
      rw [← MonoidAlgebra.single_add]
    rw [ha, add_smul]
  zero_smul φ := by
    refine coind_ext fun h => ?_
    change MonoidAlgebra.single (1 : G) (0 : R) • φ.toFun h = 0
    simp

private noncomputable def coindAct (R G Q : Type) [CommRing R] [Group G] [AddCommGroup Q]
    [Module (MonoidAlgebra R G) Q] : G →* Module.End R (Coind R G Q) where
  toFun g :=
    { toFun := fun φ => ⟨fun h => φ.toFun (h * g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ; refine coind_ext fun h => ?_; simp
  map_mul' g₁ g₂ := by ext φ; refine coind_ext fun h => ?_; simp [mul_assoc]

private noncomputable instance instModuleMonoidAlgebraCoind (R G Q : Type) [CommRing R] [Group G]
    [AddCommGroup Q] [Module (MonoidAlgebra R G) Q] :
    Module (MonoidAlgebra R G) (Coind R G Q) where
  smul a φ := MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a φ
  one_smul φ := by
    change MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) 1 φ = φ
    rw [map_one]
    rfl
  mul_smul a b φ := by
    change MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) (a * b) φ =
      MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a
        (MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) b φ)
    rw [map_mul]
    rfl
  smul_zero a := by
    change MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a 0 = 0
    exact map_zero _
  smul_add a φ ψ := by
    change MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a (φ + ψ) =
      MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a φ +
        MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a ψ
    exact map_add _ _ _
  add_smul a b φ := by
    change MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) (a + b) φ =
      MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) a φ +
        MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) b φ
    rw [map_add]
    rfl
  zero_smul φ := by
    change MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q) 0 φ = 0
    rw [map_zero]
    rfl

private lemma coind_single_smul {R G Q : Type} [CommRing R] [Group G] [AddCommGroup Q]
    [Module (MonoidAlgebra R G) Q] (g : G) (r : R) (φ : Coind R G Q) (h : G) :
    (MonoidAlgebra.single g r • φ).toFun h = MonoidAlgebra.single (1 : G) r • φ.toFun (h * g) := by
  change (MonoidAlgebra.lift R (Module.End R (Coind R G Q)) G (coindAct R G Q)
    (MonoidAlgebra.single g r) φ).toFun h = _
  rw [MonoidAlgebra.lift_single]
  rfl

private lemma injective_tateZero_subsingleton (R G Q : Type) [CommRing R] [Group G] [Fintype G]
    [AddCommGroup Q] [Module (MonoidAlgebra R G) Q]
    [hQ : Module.Injective (MonoidAlgebra R G) Q] :
    Subsingleton (tateZero R G Q) := by
  classical
  refine subsingleton_tateZero_of_surj fun q hq => ?_
  let ι : Q →ₗ[MonoidAlgebra R G] Coind R G Q :=
    { toFun := fun x => ⟨fun h => MonoidAlgebra.single h (1 : R) • x⟩
      map_add' := fun x y => by
        refine coind_ext fun h => ?_
        change MonoidAlgebra.single h (1 : R) • (x + y) =
          MonoidAlgebra.single h (1 : R) • x + MonoidAlgebra.single h (1 : R) • y
        exact smul_add _ _ _
      map_smul' := fun a x => by
        refine coind_ext fun h => ?_
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          change MonoidAlgebra.single h (1 : R) • (MonoidAlgebra.single g (1 : R) • x) =
            (MonoidAlgebra.single g (1 : R) • (⟨fun h' => MonoidAlgebra.single h' (1 : R) • x⟩ : Coind R G Q)).toFun h
          rw [coind_single_smul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
          have h1 : (MonoidAlgebra.single (1 : G) (1 : R) : MonoidAlgebra R G) = 1 := rfl
          rw [h1, one_smul]
        | add a b ha hb =>
          change MonoidAlgebra.single h (1 : R) • ((a + b) • x) =
            ((a + b) • (⟨fun h' => MonoidAlgebra.single h' (1 : R) • x⟩ : Coind R G Q)).toFun h
          rw [add_smul, smul_add, add_smul]
          exact congrArg₂ (· + ·) ha hb
        | smul r a ha =>
          change MonoidAlgebra.single h (1 : R) • ((r • a) • x) =
            ((r • a) • (⟨fun h' => MonoidAlgebra.single h' (1 : R) • x⟩ : Coind R G Q)).toFun h
          rw [smul_eq_single_mul, mul_smul, mul_smul, coind_single_smul, mul_one]
          have hcomm : MonoidAlgebra.single h (1 : R) • (MonoidAlgebra.single (1 : G) r • (a • x)) =
              MonoidAlgebra.single (1 : G) r • (MonoidAlgebra.single h (1 : R) • (a • x)) := by
            rw [← mul_smul (MonoidAlgebra.single h (1 : R)), MonoidAlgebra.single_mul_single,
              ← mul_smul (MonoidAlgebra.single (1 : G) r), MonoidAlgebra.single_mul_single]
            simp only [one_mul, mul_one]
          rw [hcomm]
          exact congrArg (MonoidAlgebra.single (1 : G) r • ·) ha }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have h1 := congrArg (fun φ : Coind R G Q => φ.toFun (1 : G)) hxy
    change MonoidAlgebra.single (1 : G) (1 : R) • x =
        MonoidAlgebra.single (1 : G) (1 : R) • y at h1
    have h1_eq : (MonoidAlgebra.single (1 : G) (1 : R) : MonoidAlgebra R G) = 1 := rfl
    rwa [h1_eq, one_smul, one_smul] at h1
  obtain ⟨π, hπ⟩ := hQ.out ι hι_inj (LinearMap.id)
  let φ₀ : Coind R G Q := ⟨fun h => if h = 1 then q else 0⟩
  have hnorm_φ₀ : normElement R G • φ₀ = ι q := by
    refine coind_ext fun h => ?_
    dsimp [normElement]
    rw [Finset.sum_smul]
    have hsum_toFun : ∀ (s : Finset G) (F : G → Coind R G Q),
        (∑ g ∈ s, F g).toFun h = ∑ g ∈ s, (F g).toFun h := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg ((F a).toFun h + ·) ih
    rw [hsum_toFun]
    simp_rw [coind_single_smul]
    have h1_eq : (MonoidAlgebra.single (1 : G) (1 : R) : MonoidAlgebra R G) = 1 := rfl
    simp_rw [h1_eq, one_smul]
    have hterm : ∀ g : G, φ₀.toFun (h * g) = if g = h⁻¹ then q else 0 := by
      intro g
      dsimp [φ₀]
      by_cases hg : g = h⁻¹
      · subst hg; simp
      · have hne : h * g ≠ 1 := fun heq => hg (eq_inv_of_mul_eq_one_right heq)
        simp [hg, hne]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
    exact (hq h).symm
  refine ⟨π φ₀, ?_⟩
  rw [← map_smul, hnorm_φ₀]
  exact hπ q

/-! ### Part 3: Concrete Counterexamples with `G = Multiplicative (ZMod 2)` and `R = ℤ` -/

private abbrev G2 : Type := Multiplicative (ZMod 2)

private structure TrivMod (M : Type) where
  val : M


private lemma trivMod_ext {M : Type} {a b : TrivMod M} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr
private instance (M : Type) [AddCommGroup M] : AddCommGroup (TrivMod M) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := trivMod_ext <| add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := trivMod_ext <| zero_add _
  add_zero a := trivMod_ext <| add_zero _
  neg a := ⟨-a.val⟩
  neg_add_cancel a := trivMod_ext <| neg_add_cancel _
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := trivMod_ext <| zero_nsmul _
  nsmul_succ n a := trivMod_ext <| succ_nsmul _ _
  zsmul z a := ⟨z • a.val⟩
  zsmul_zero' a := trivMod_ext <| zero_zsmul _
  zsmul_succ' n a := trivMod_ext <| SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := trivMod_ext <| SubNegMonoid.zsmul_neg' n a.val
  add_comm a b := trivMod_ext <| add_comm _ _

private noncomputable instance instModuleIntTrivMod (M : Type) [AddCommGroup M] :
    Module ℤ (TrivMod M) where
  smul r a := ⟨r • a.val⟩
  one_smul a := trivMod_ext <| one_smul _ a.val
  mul_smul r s a := trivMod_ext <| mul_smul r s a.val
  smul_zero r := trivMod_ext <| smul_zero r
  smul_add r a b := trivMod_ext <| smul_add r a.val b.val
  add_smul r s a := trivMod_ext <| add_smul r s a.val
  zero_smul a := trivMod_ext <| zero_smul _ a.val

private noncomputable instance instModuleMonoidAlgebraTrivMod (M : Type) [AddCommGroup M] :
    Module (MonoidAlgebra ℤ G2) (TrivMod M) where
  smul a m := MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a m
  one_smul m := by
    change MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 1 m = m
    rw [map_one]
    rfl
  mul_smul a b m := by
    change MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 (a * b) m =
      MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a
        (MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 b m)
    rw [map_mul]
    rfl
  smul_zero a := by
    change MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a 0 = 0
    exact map_zero _
  smul_add a m n := by
    change MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a (m + n) =
      MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a m +
        MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a n
    exact map_add _ _ _
  add_smul a b m := by
    change MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 (a + b) m =
      MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 a m +
        MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 b m
    rw [map_add]
    rfl
  zero_smul m := by
    change MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 0 m = 0
    rw [map_zero]
    rfl

private lemma trivMod_single_smul {M : Type} [AddCommGroup M] (g : G2) (r : ℤ) (m : TrivMod M) :
    (MonoidAlgebra.single g r • m).val = r • m.val := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (TrivMod M)) G2 1 (MonoidAlgebra.single g r) m).val = r • m.val
  rw [MonoidAlgebra.lift_single]
  rfl

private lemma trivMod_norm_smul {M : Type} [AddCommGroup M] (m : TrivMod M) :
    (normElement ℤ G2 • m).val = (2 : ℤ) • m.val := by
  dsimp [normElement]
  rw [Finset.sum_smul]
  have hsum_val : ∀ (s : Finset G2) (F : G2 → TrivMod M),
      (∑ g ∈ s, F g).val = ∑ g ∈ s, (F g).val := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((F a).val + ·) ih
  rw [hsum_val]
  simp_rw [trivMod_single_smul, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card G2 = 2 := ZMod.card 2
  rw [hcard, one_smul, two_smul, two_smul]

private lemma trivMod_invariants {M : Type} [AddCommGroup M] (m : TrivMod M) :
    m ∈ invariants ℤ G2 (TrivMod M) := by
  intro g
  refine trivMod_ext ?_
  rw [trivMod_single_smul, one_smul]

private def trivLinear {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    TrivMod M →ₗ[MonoidAlgebra ℤ G2] TrivMod N where
  toFun m := ⟨f m.val⟩
  map_add' a b := trivMod_ext <| f.map_add _ _
  map_smul' a m := by
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      refine trivMod_ext ?_
      change f (MonoidAlgebra.single g (1 : ℤ) • m).val =
        (MonoidAlgebra.single g (1 : ℤ) • (⟨f m.val⟩ : TrivMod N)).val
      rw [trivMod_single_smul, trivMod_single_smul, one_smul, one_smul]
    | add a b ha hb =>
      refine trivMod_ext ?_
      change f ((a + b) • m).val = ((a + b) • (⟨f m.val⟩ : TrivMod N)).val
      rw [add_smul, add_smul]
      have hva : ((a • m + b • m : TrivMod M)).val = (a • m).val + (b • m).val := rfl
      have hvb : ((a • (⟨f m.val⟩ : TrivMod N) + b • ⟨f m.val⟩)).val =
          (a • (⟨f m.val⟩ : TrivMod N)).val + (b • (⟨f m.val⟩ : TrivMod N)).val := rfl
      rw [hva, hvb, f.map_add]
      exact congrArg₂ (· + ·) (congrArg TrivMod.val ha) (congrArg TrivMod.val hb)
    | smul r a ha =>
      refine trivMod_ext ?_
      change f ((r • a) • m).val = ((r • a) • (⟨f m.val⟩ : TrivMod N)).val
      rw [smul_eq_single_mul, mul_smul, mul_smul, trivMod_single_smul, trivMod_single_smul, f.map_zsmul]
      exact congrArg (r • ·) (congrArg TrivMod.val ha)

private lemma nontrivial_tateZero_int :
    Nontrivial (tateZero ℤ G2 (TrivMod ℤ)) := by
  refine ⟨⟨QuotientAddGroup.mk ⟨⟨1⟩, trivMod_invariants ⟨1⟩⟩, 0, ?_⟩⟩
  intro heq
  change (QuotientAddGroup.mk ⟨⟨1⟩, trivMod_invariants ⟨1⟩⟩ :
    invariants ℤ G2 (TrivMod ℤ) ⧸
      (normRange ℤ G2 (TrivMod ℤ)).comap (invariants ℤ G2 (TrivMod ℤ)).subtype) = 0 at heq
  rw [QuotientAddGroup.eq_zero_iff] at heq
  rcases heq with ⟨y, hy⟩
  have hval : (normElement ℤ G2 • y).val = (1 : ℤ) := congrArg TrivMod.val hy
  rw [trivMod_norm_smul, smul_eq_mul] at hval
  omega

private lemma not_left_exact_example :
    ∃ (R G A B C : Type) (_ : CommRing R) (_ : Group G) (_ : Fintype G)
      (_ : AddCommGroup A) (_ : Module (MonoidAlgebra R G) A)
      (_ : AddCommGroup B) (_ : Module (MonoidAlgebra R G) B)
      (_ : AddCommGroup C) (_ : Module (MonoidAlgebra R G) C)
      (f : A →ₗ[MonoidAlgebra R G] B) (g : B →ₗ[MonoidAlgebra R G] C),
      Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.ker g = LinearMap.range f ∧
      ¬ Function.Injective (tateZeroMap f) := by
  let f : TrivMod ℤ →ₗ[MonoidAlgebra ℤ G2] TrivMod ℤ := trivLinear (AddMonoidHom.mulLeft (2 : ℤ))
  let g : TrivMod ℤ →ₗ[MonoidAlgebra ℤ G2] TrivMod (ZMod 2) := trivLinear (Int.castAddHom (ZMod 2))
  refine ⟨ℤ, G2, TrivMod ℤ, TrivMod ℤ, TrivMod (ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hval := congrArg TrivMod.val hxy
    change (2 : ℤ) * x.val = (2 : ℤ) * y.val at hval
    refine trivMod_ext ?_
    omega
  · intro z
    refine ⟨⟨z.val.val⟩, ?_⟩
    refine trivMod_ext ?_
    change ((z.val.val : ℤ) : ZMod 2) = z.val
    simp
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hval : ((x.val : ℤ) : ZMod 2) = 0 := congrArg TrivMod.val hx
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hval
      rcases hval with ⟨y, hy⟩
      refine ⟨⟨y⟩, ?_⟩
      refine trivMod_ext ?_
      change (2 : ℤ) * y = x.val
      norm_num at hy
      omega
    · rintro ⟨y, rfl⟩
      refine trivMod_ext ?_
      change (((2 : ℤ) * y.val : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨y.val, rfl⟩
  · intro hinj
    have h0 : tateZeroMap f (QuotientAddGroup.mk ⟨⟨1⟩, trivMod_invariants ⟨1⟩⟩) =
        tateZeroMap f 0 := by
      rw [map_zero]
      change (QuotientAddGroup.mk _ :
        invariants ℤ G2 (TrivMod ℤ) ⧸
          (normRange ℤ G2 (TrivMod ℤ)).comap (invariants ℤ G2 (TrivMod ℤ)).subtype) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨⟨1⟩, ?_⟩
      refine trivMod_ext ?_
      rw [trivMod_norm_smul, smul_eq_mul]
      rfl
    have h1 : (QuotientAddGroup.mk ⟨⟨1⟩, trivMod_invariants ⟨1⟩⟩ :
        tateZero ℤ G2 (TrivMod ℤ)) = 0 := hinj h0
    change (QuotientAddGroup.mk ⟨⟨1⟩, trivMod_invariants ⟨1⟩⟩ :
      invariants ℤ G2 (TrivMod ℤ) ⧸
        (normRange ℤ G2 (TrivMod ℤ)).comap (invariants ℤ G2 (TrivMod ℤ)).subtype) = 0 at h1
    rw [QuotientAddGroup.eq_zero_iff] at h1
    rcases h1 with ⟨y, hy⟩
    have hval : (normElement ℤ G2 • y).val = (1 : ℤ) := congrArg TrivMod.val hy
    rw [trivMod_norm_smul, smul_eq_mul] at hval
    omega

private lemma not_right_exact_example :
    ∃ (R G A B C : Type) (_ : CommRing R) (_ : Group G) (_ : Fintype G)
      (_ : AddCommGroup A) (_ : Module (MonoidAlgebra R G) A)
      (_ : AddCommGroup B) (_ : Module (MonoidAlgebra R G) B)
      (_ : AddCommGroup C) (_ : Module (MonoidAlgebra R G) C)
      (f : A →ₗ[MonoidAlgebra R G] B) (g : B →ₗ[MonoidAlgebra R G] C),
      Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.ker g = LinearMap.range f ∧
      ¬ Function.Surjective (tateZeroMap g) := by
  let aug : MonoidAlgebra ℤ G2 →ₗ[MonoidAlgebra ℤ G2] TrivMod ℤ :=
    { toFun := fun a => ⟨∑ g : G2, a.coeff g⟩
      map_add' := fun a b => by
        refine trivMod_ext ?_
        change ∑ g : G2, (a + b).coeff g = (∑ g : G2, a.coeff g) + (∑ g : G2, b.coeff g)
        simp [MonoidAlgebra.coeff_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        induction r using MonoidAlgebra.induction_on with
        | of g₀ =>
          refine trivMod_ext ?_
          change (∑ g : G2, (MonoidAlgebra.single g₀ (1 : ℤ) * a).coeff g) =
            (MonoidAlgebra.single g₀ (1 : ℤ) • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ)).val
          rw [trivMod_single_smul, one_smul]
          have h1 : ∀ g : G2, (MonoidAlgebra.single g₀ (1 : ℤ) * a).coeff g = a.coeff (g₀⁻¹ * g) := by
            intro g
            rw [coeff_single_mul, one_mul]
          simp_rw [h1]
          exact Fintype.sum_equiv (Equiv.mulLeft g₀⁻¹) _ _ fun _ => rfl
        | add r₁ r₂ hr₁ hr₂ =>
          refine trivMod_ext ?_
          change (∑ g : G2, ((r₁ + r₂) * a).coeff g) =
            ((r₁ + r₂) • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ)).val
          rw [add_mul, add_smul]
          have hsum : (∑ g : G2, (r₁ * a + r₂ * a).coeff g) =
              (∑ g : G2, (r₁ * a).coeff g) + (∑ g : G2, (r₂ * a).coeff g) := by
            simp [MonoidAlgebra.coeff_add, Finset.sum_add_distrib]
          have hva : ((r₁ • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ) +
              r₂ • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ))).val =
              (r₁ • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ)).val +
              (r₂ • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ)).val := rfl
          rw [hsum, hva]
          exact congrArg₂ (· + ·) (congrArg TrivMod.val hr₁) (congrArg TrivMod.val hr₂)
        | smul c r hr =>
          refine trivMod_ext ?_
          change (∑ g : G2, ((c • r) * a).coeff g) =
            ((c • r) • (⟨∑ g : G2, a.coeff g⟩ : TrivMod ℤ)).val
          rw [smul_eq_single_mul, mul_assoc, mul_smul, trivMod_single_smul]
          have h1 : ∑ g : G2, (MonoidAlgebra.single (1 : G2) c * (r * a)).coeff g =
              ∑ g : G2, c * (r * a).coeff g := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [coeff_single_mul, inv_one, one_mul]
          rw [h1, ← Finset.mul_sum]
          exact congrArg (c * ·) (congrArg TrivMod.val hr) }
  let K : Submodule (MonoidAlgebra ℤ G2) (MonoidAlgebra ℤ G2) := LinearMap.ker aug
  let f : K →ₗ[MonoidAlgebra ℤ G2] MonoidAlgebra ℤ G2 := K.subtype
  refine ⟨ℤ, G2, K, MonoidAlgebra ℤ G2, TrivMod ℤ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, aug, Subtype.coe_injective, ?_, ?_, ?_⟩
  · intro m
    refine ⟨MonoidAlgebra.single (1 : G2) m.val, ?_⟩
    refine trivMod_ext ?_
    change ∑ g : G2, Finsupp.single (1 : G2) m.val g = m.val
    simp
  · exact (Submodule.range_subtype K).symm
  · intro hsurj
    have hsub : Subsingleton (tateZero ℤ G2 (MonoidAlgebra ℤ G2)) :=
      projective_tateZero_subsingleton ℤ G2 (MonoidAlgebra ℤ G2)
    have hnt : Nontrivial (tateZero ℤ G2 (TrivMod ℤ)) := nontrivial_tateZero_int
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    obtain ⟨a, ha⟩ := hsurj x
    obtain ⟨b, hb⟩ := hsurj y
    rw [Subsingleton.elim a b] at ha
    exact hxy (ha.symm.trans hb)

end Mo483478Proof

theorem OMA.solution : type_of% @OMA.S_mo_483478.main := by
  refine ⟨?_, ?_, ?_, Mo483478Proof.not_left_exact_example, Mo483478Proof.not_right_exact_example⟩
  · intro R G P _ _ _ _ _ _
    exact Mo483478Proof.projective_tateZero_subsingleton R G P
  · intro R G Q _ _ _ _ _ _
    exact Mo483478Proof.injective_tateZero_subsingleton R G Q
  · exact ⟨ℤ, Mo483478Proof.G2, Mo483478Proof.TrivMod ℤ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, Mo483478Proof.nontrivial_tateZero_int⟩
