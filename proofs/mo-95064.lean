/-
Proof of MathOverflow 95064: Finitely Presented Objects in The Category of
Quasi-Coherent Sheaves.
Zero extra imports (`OMAStatements.S_mo_95064` only).
-/
import OMAStatements.S_mo_95064

namespace OMA.P_mo_95064

open OMA.S_mo_95064

universe u

/-! ### Section 1: Module, free module, and directed colimit infrastructure -/

private theorem mod_add_left_cancel {R : Type u} [CommRing R] (M : RMod.{u} R)
    {x y z : M.Carrier} (h : M.add x y = M.add x z) : y = z := by
  calc
    y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [M.add_comm (M.neg x) x, M.add_neg]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) (M.add x z) := by rw [h]
    _ = M.add (M.add (M.neg x) x) z := (M.add_assoc _ _ _).symm
    _ = M.add M.zero z := by rw [M.add_comm (M.neg x) x, M.add_neg]
    _ = z := M.zero_add z

private theorem mod_smul_zero {R : Type u} [CommRing R] (M : RMod.{u} R) (r : R) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.add_zero, M.add_zero]

private theorem mod_zero_smul {R : Type u} [CommRing R] (M : RMod.{u} R) (x : M.Carrier) :
    M.smul 0 x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul 0 x)
  rw [← M.add_smul, zero_add, M.add_zero]

private theorem mod_smul_neg {R : Type u} [CommRing R] (M : RMod.{u} R) (r : R) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_add_left_cancel M (x := M.smul r x)
  rw [← M.smul_add, M.add_neg, mod_smul_zero, M.add_neg]

private theorem mod_neg_add {R : Type u} [CommRing R] (M : RMod.{u} R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_add_left_cancel M (x := M.add x y)
  rw [M.add_neg]
  calc
    M.zero = M.add M.zero M.zero := (M.add_zero M.zero).symm
    _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by rw [M.add_neg, M.add_neg]
    _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := M.add_assoc _ _ _
    _ = M.add x (M.add (M.add (M.neg x) y) (M.neg y)) := by rw [← M.add_assoc (M.neg x)]
    _ = M.add x (M.add (M.add y (M.neg x)) (M.neg y)) := by rw [M.add_comm (M.neg x) y]
    _ = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := by rw [M.add_assoc y]
    _ = M.add (M.add x y) (M.add (M.neg x) (M.neg y)) := (M.add_assoc _ _ _).symm

private theorem mod_neg_zero {R : Type u} [CommRing R] (M : RMod.{u} R) :
    M.neg M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.zero)
  rw [M.add_neg, M.zero_add]

private theorem mod_sub_eq_zero_iff {R : Type u} [CommRing R] (M : RMod.{u} R)
    (x y : M.Carrier) : M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = M.add x M.zero := (M.add_zero x).symm
      _ = M.add x (M.add (M.neg y) y) := by rw [M.add_comm (M.neg y) y, M.add_neg]
      _ = M.add (M.add x (M.neg y)) y := (M.add_assoc _ _ _).symm
      _ = M.add M.zero y := by rw [h]
      _ = y := M.zero_add y
  · intro h; rw [h, M.add_neg]

private theorem rhom_map_zero {R : Type u} [CommRing R] {M N : RMod.{u} R} (f : RHom M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.add_zero, N.add_zero]

private theorem rhom_map_neg {R : Type u} [CommRing R] {M N : RMod.{u} R} (f : RHom M N)
    (x : M.Carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_add_left_cancel N (x := f.toFun x)
  rw [← f.map_add, M.add_neg, rhom_map_zero, N.add_neg]

private theorem semi_map_zero {R S : Type u} [CommRing R] [CommRing S]
    {ρ : RingHom R S} {M : RMod.{u} R} {N : RMod.{u} S} (f : SemiLinear ρ M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.add_zero, N.add_zero]

private theorem modSum_congr {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat}
    {f g : Fin m → M.Carrier} (h : ∀ i, f i = g i) : modSum M f = modSum M g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [modSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem modSum_zero {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat} :
    modSum M (m := m) (fun _ => M.zero) = M.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [modSum, ih, M.add_zero]

private theorem modSum_add {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat}
    (f g : Fin m → M.Carrier) :
    modSum M (fun i => M.add (f i) (g i)) = M.add (modSum M f) (modSum M g) := by
  induction m with
  | zero => simp [modSum, M.add_zero]
  | succ m ih =>
    simp only [modSum, ih]
    calc
      M.add (M.add (modSum M fun i => f i.castSucc) (modSum M fun i => g i.castSucc))
          (M.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))
        = M.add (modSum M fun i => f i.castSucc)
            (M.add (modSum M fun i => g i.castSucc)
              (M.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))) := M.add_assoc _ _ _
      _ = M.add (modSum M fun i => f i.castSucc)
            (M.add (f ⟨m, Nat.lt_succ_self m⟩)
              (M.add (modSum M fun i => g i.castSucc) (g ⟨m, Nat.lt_succ_self m⟩))) := by
            rw [← M.add_assoc (modSum M fun i => g i.castSucc),
              M.add_comm (modSum M fun i => g i.castSucc) (f ⟨m, Nat.lt_succ_self m⟩),
              M.add_assoc]
      _ = M.add (M.add (modSum M fun i => f i.castSucc) (f ⟨m, Nat.lt_succ_self m⟩))
            (M.add (modSum M fun i => g i.castSucc) (g ⟨m, Nat.lt_succ_self m⟩)) :=
            (M.add_assoc _ _ _).symm

private theorem modSum_neg {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat}
    (f : Fin m → M.Carrier) :
    modSum M (fun i => M.neg (f i)) = M.neg (modSum M f) := by
  induction m with
  | zero => simp [modSum, mod_neg_zero]
  | succ m ih =>
    simp only [modSum, ih, mod_neg_add]

private theorem modSum_smul {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat}
    (r : R) (f : Fin m → M.Carrier) :
    modSum M (fun i => M.smul r (f i)) = M.smul r (modSum M f) := by
  induction m with
  | zero => simp [modSum, mod_smul_zero]
  | succ m ih =>
    simp only [modSum, ih, M.smul_add]

private theorem rhom_map_modSum {R : Type u} [CommRing R] {M N : RMod.{u} R}
    (φ : RHom M N) {m : Nat} (f : Fin m → M.Carrier) :
    φ.toFun (modSum M f) = modSum N (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => exact rhom_map_zero φ
  | succ m ih =>
    simp only [modSum, φ.map_add, ih]

private theorem semi_map_modSum {R S : Type u} [CommRing R] [CommRing S]
    {ρ : RingHom R S} {M : RMod.{u} R} {N : RMod.{u} S}
    (φ : SemiLinear ρ M N) {m : Nat} (f : Fin m → M.Carrier) :
    φ.toFun (modSum M f) = modSum N (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => exact semi_map_zero φ
  | succ m ih =>
    simp only [modSum, φ.map_add, ih]

private theorem modSum_single {R : Type u} [CommRing R] (M : RMod.{u} R) {m : Nat}
    (i₀ : Fin m) (f : Fin m → M.Carrier) (h : ∀ i, i ≠ i₀ → f i = M.zero) :
    modSum M f = f i₀ := by
  induction m with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    simp only [modSum]
    by_cases hlt : i₀.val < m
    · have hlast : f ⟨m, Nat.lt_succ_self m⟩ = M.zero := by
        apply h; intro e; have : m = i₀.val := congrArg Fin.val e; omega
      rw [hlast, M.add_zero]
      exact ih ⟨i₀.val, hlt⟩ (fun i => f i.castSucc) (fun i hi =>
        h i.castSucc (fun e => hi (Fin.ext (congrArg Fin.val e : i.val = i₀.val))))
    · have hi₀ : i₀ = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; change i₀.val = m; have := i₀.isLt; omega
      subst hi₀
      have hpref : modSum M (fun i : Fin m => f i.castSucc) = M.zero := by
        rw [modSum_congr M (fun i => h i.castSucc (fun e => by
          have : i.val = m := congrArg Fin.val e; have := i.isLt; omega)), modSum_zero]
      rw [hpref, M.zero_add]

/-- Standard basis vector `e_i` of `freeMod R n`. -/
private def stdBasis (R : Type u) [CommRing R] (n : Nat) (i : Fin n) :
    (freeMod R n).Carrier :=
  fun j => if j = i then 1 else 0

private theorem freeMod_eval_modSum {R : Type u} [CommRing R] {n m : Nat}
    (f : Fin m → (freeMod R n).Carrier) (j : Fin n) :
    modSum (freeMod R n) f j = modSum (freeMod R 1) (fun i _ => f i j) ⟨0, Nat.zero_lt_succ 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change modSum (freeMod R n) (fun i => f i.castSucc) j + f ⟨m, Nat.lt_succ_self m⟩ j = _
    rw [ih (fun i => f i.castSucc)]
    rfl

private theorem freeMod_expand {R : Type u} [CommRing R] {n : Nat}
    (x : (freeMod R n).Carrier) :
    x = modSum (freeMod R n) (fun i => (freeMod R n).smul (x i) (stdBasis R n i)) := by
  funext j
  have hsingle : ∀ i : Fin n, i ≠ j → (freeMod R n).smul (x i) (stdBasis R n i) j = 0 := by
    intro i hi
    have hne : j ≠ i := fun h => hi h.symm
    change x i * (if j = i then 1 else 0) = 0
    rw [if_neg hne, mul_zero]
  have hsum : ∀ {m : Nat} (g : Fin m → (freeMod R n).Carrier),
      (∀ i, g i j = 0) → modSum (freeMod R n) g j = 0 := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro g hg
      change modSum (freeMod R n) (fun i => g i.castSucc) j + g ⟨m, Nat.lt_succ_self m⟩ j = 0
      rw [ih (fun i => g i.castSucc) (fun i => hg i.castSucc), hg ⟨m, Nat.lt_succ_self m⟩, add_zero]
  have hpick : ∀ {m : Nat} (j₀ : Fin m) (g : Fin m → (freeMod R n).Carrier),
      (∀ i, i ≠ j₀ → g i j = 0) → modSum (freeMod R n) g j = g j₀ j := by
    intro m
    induction m with
    | zero => intro j₀; exact Fin.elim0 j₀
    | succ m ih =>
      intro j₀ g hg
      change modSum (freeMod R n) (fun i => g i.castSucc) j + g ⟨m, Nat.lt_succ_self m⟩ j = g j₀ j
      by_cases hlt : j₀.val < m
      · have hlast : g ⟨m, Nat.lt_succ_self m⟩ j = 0 :=
          hg ⟨m, Nat.lt_succ_self m⟩ (fun e => by have : m = j₀.val := congrArg Fin.val e; omega)
        rw [hlast, add_zero]
        exact ih ⟨j₀.val, hlt⟩ (fun i => g i.castSucc) (fun i hi =>
          hg i.castSucc (fun e => hi (Fin.ext (congrArg Fin.val e : i.val = j₀.val))))
      · have hj₀ : j₀ = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; change j₀.val = m; have := j₀.isLt; omega
        subst hj₀
        rw [hsum (fun i => g i.castSucc) (fun i => hg i.castSucc (fun e => by
          have : i.val = m := congrArg Fin.val e; have := i.isLt; omega)), zero_add]
  rw [hpick j _ hsingle]
  change x j = x j * (if j = j then 1 else 0)
  rw [if_pos rfl, mul_one]

/-- Universal property of `freeMod R n`: linear map sending `e_i` to `y i`. -/
private def freeModLift {R : Type u} [CommRing R] {n : Nat} {N : RMod.{u} R}
    (y : Fin n → N.Carrier) : RHom (freeMod R n) N where
  toFun x := modSum N (fun i => N.smul (x i) (y i))
  map_add x₁ x₂ := by
    rw [← modSum_add N]
    apply modSum_congr N
    intro i
    exact N.add_smul (x₁ i) (x₂ i) (y i)
  map_smul r x := by
    rw [← modSum_smul N]
    apply modSum_congr N
    intro i
    exact N.mul_smul r (x i) (y i)

private theorem freeModLift_basis {R : Type u} [CommRing R] {n : Nat} {N : RMod.{u} R}
    (y : Fin n → N.Carrier) (i : Fin n) :
    (freeModLift y).toFun (stdBasis R n i) = y i := by
  change modSum N (fun j => N.smul (if j = i then 1 else 0) (y j)) = y i
  rw [modSum_single N i]
  · rw [if_pos rfl, N.one_smul]
  · intro j hj
    rw [if_neg hj, mod_zero_smul]

private theorem freeMod_hom_eq {R : Type u} [CommRing R] {n : Nat} {N : RMod.{u} R}
    (φ ψ : RHom (freeMod R n) N)
    (h : ∀ i : Fin n, φ.toFun (stdBasis R n i) = ψ.toFun (stdBasis R n i)) :
    ∀ x, φ.toFun x = ψ.toFun x := by
  intro x
  have hx := freeMod_expand x
  calc
    φ.toFun x = φ.toFun (modSum (freeMod R n) (fun i => (freeMod R n).smul (x i) (stdBasis R n i))) :=
      congrArg φ.toFun hx
    _ = modSum N (fun i => φ.toFun ((freeMod R n).smul (x i) (stdBasis R n i))) := rhom_map_modSum φ _
    _ = modSum N (fun i => ψ.toFun ((freeMod R n).smul (x i) (stdBasis R n i))) := by
      apply modSum_congr N
      intro i
      rw [φ.map_smul, ψ.map_smul, h i]
    _ = ψ.toFun (modSum (freeMod R n) (fun i => (freeMod R n).smul (x i) (stdBasis R n i))) :=
      (rhom_map_modSum ψ _).symm
    _ = ψ.toFun x := congrArg ψ.toFun hx.symm

private def rhom_comp_apply {R : Type u} [CommRing R] {L M N : RMod.{u} R}
    (g : RHom M N) (f : RHom L M) : RHom L N :=
  { toFun := fun x => g.toFun (f.toFun x)
    map_add := fun x y => by rw [f.map_add, g.map_add]
    map_smul := fun r x => by rw [f.map_smul, g.map_smul] }

private theorem dirLimIn_eq_iff {R : Type u} [CommRing R] {I : Type u}
    (D : DirSystem.{u} R I) (i j : I) (x : (D.obj i).Carrier) (y : (D.obj j).Carrier) :
    dirLimIn D i x = dirLimIn D j y ↔
      ∃ (k : I) (hi : D.le i k) (hj : D.le j k),
        (D.map hi).toFun x = (D.map hj).toFun y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private theorem dirLimIn_map {R : Type u} [CommRing R] {I : Type u}
    (D : DirSystem.{u} R I) {i j : I} (hij : D.le i j) (x : (D.obj i).Carrier) :
    dirLimIn D j ((D.map hij).toFun x) = dirLimIn D i x :=
  Quotient.sound ⟨j, D.le_refl j, hij, D.map_id j _⟩

private theorem directed_fin {I : Type u} (le : I → I → Prop)
    (hne : Nonempty I) (_hrefl : ∀ i, le i i)
    (htrans : ∀ {i j k}, le i j → le j k → le i k)
    (hdir : ∀ i j, ∃ k, le i k ∧ le j k) :
    ∀ {m : Nat} (idx : Fin m → I), ∃ k : I, ∀ r : Fin m, le (idx r) k := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨i₀⟩ := hne
    exact ⟨i₀, fun r => Fin.elim0 r⟩
  | succ m ih =>
    intro idx
    obtain ⟨k₁, hk₁⟩ := ih (fun r => idx r.castSucc)
    obtain ⟨k, hk1k, hlast⟩ := hdir k₁ (idx ⟨m, Nat.lt_succ_self m⟩)
    refine ⟨k, fun r => ?_⟩
    by_cases h : r.val < m
    · exact htrans (hk₁ ⟨r.val, h⟩) hk1k
    · have hr : r = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; change r.val = m; have := r.isLt; omega
      subst hr; exact hlast

private theorem directed_fin2 {I : Type u} (le : I → I → Prop)
    (hne : Nonempty I) (hrefl : ∀ i, le i i)
    (htrans : ∀ {i j k}, le i j → le j k → le i k)
    (hdir : ∀ i j, ∃ k, le i k ∧ le j k)
    {m n : Nat} (idx : Fin m → Fin n → I) :
    ∃ k : I, ∀ (r : Fin m) (s : Fin n), le (idx r s) k := by
  have hrow : ∀ r : Fin m, ∃ k : I, ∀ s : Fin n, le (idx r s) k := fun r =>
    directed_fin le hne hrefl htrans hdir (idx r)
  let rowK : Fin m → I := fun r => Classical.choose (hrow r)
  obtain ⟨k, hk⟩ := directed_fin le hne hrefl htrans hdir rowK
  exact ⟨k, fun r s => htrans (Classical.choose_spec (hrow r) s) (hk r)⟩

/-! ### Section 2: Part 1 — Affine equivalence `IsFinitelyPresented F <-> IsCompactMod F` -/

private theorem dirLim_add_compat {R : Type u} [CommRing R] {I : Type u}
    (D : DirSystem.{u} R I) {i : I} (x y : (D.obj i).Carrier)
    {j : I} (a b : (D.obj j).Carrier)
    (hx : dirLimIn D j a = dirLimIn D i x) (hy : dirLimIn D j b = dirLimIn D i y) :
    dirLimIn D j ((D.obj j).add a b) = dirLimIn D i ((D.obj i).add x y) := by
  obtain ⟨k₁, hj1, hi1, h1⟩ := (dirLimIn_eq_iff D j i a x).mp hx
  obtain ⟨k₂, hj2, hi2, h2⟩ := (dirLimIn_eq_iff D j i b y).mp hy
  obtain ⟨k, hk1, hk2⟩ := D.directed k₁ k₂
  apply (dirLimIn_eq_iff D j i _ _).mpr
  refine ⟨k, D.le_trans hj1 hk1, D.le_trans hi1 hk1, ?_⟩
  rw [(D.map _).map_add, (D.map _).map_add]
  have h1' : (D.map (D.le_trans hj1 hk1)).toFun a = (D.map (D.le_trans hi1 hk1)).toFun x := by
    rw [← D.map_comp hj1 hk1, ← D.map_comp hi1 hk1, h1]
  have h2' : (D.map (D.le_trans hj1 hk1)).toFun b = (D.map (D.le_trans hi1 hk1)).toFun y := by
    calc
      (D.map (D.le_trans hj1 hk1)).toFun b
        = (D.map (D.le_trans hj2 hk2)).toFun b := rfl
      _ = (D.map hk2).toFun ((D.map hj2).toFun b) := (D.map_comp hj2 hk2 b).symm
      _ = (D.map hk2).toFun ((D.map hi2).toFun y) := by rw [h2]
      _ = (D.map (D.le_trans hi2 hk2)).toFun y := D.map_comp hi2 hk2 y
      _ = (D.map (D.le_trans hi1 hk1)).toFun y := rfl
  rw [h1', h2']

private theorem dirLim_smul_compat {R : Type u} [CommRing R] {I : Type u}
    (D : DirSystem.{u} R I) {i : I} (r : R) (x : (D.obj i).Carrier)
    {j : I} (a : (D.obj j).Carrier) (hx : dirLimIn D j a = dirLimIn D i x) :
    dirLimIn D j ((D.obj j).smul r a) = dirLimIn D i ((D.obj i).smul r x) := by
  obtain ⟨k, hj, hi, h⟩ := (dirLimIn_eq_iff D j i a x).mp hx
  apply (dirLimIn_eq_iff D j i _ _).mpr
  refine ⟨k, hj, hi, ?_⟩
  rw [(D.map hj).map_smul, (D.map hi).map_smul, h]

private theorem fp_implies_compact {R : Type u} [CommRing R] (F : RMod.{u} R)
    (hfp : IsFinitelyPresented F) : IsCompactMod F := by
  obtain ⟨m, n, f, p, hpSurj, hpKer⟩ := hfp
  intro I D
  constructor
  · -- Surjectivity: lift `g : F -> colim D` through some `D.obj k`.
    intro g hgAdd hgSmul
    have hrep : ∀ r : Fin n, ∃ (i : I) (y : (D.obj i).Carrier),
        dirLimIn D i y = g (p.toFun (stdBasis R n r)) := by
      intro r
      obtain ⟨⟨i, y⟩, hy⟩ := Quotient.exists_rep (g (p.toFun (stdBasis R n r)))
      exact ⟨i, y, hy⟩
    let idx : Fin n → I := fun r => Classical.choose (hrep r)
    obtain ⟨i, hi⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed idx
    let y : Fin n → (D.obj i).Carrier := fun r =>
      (D.map (hi r)).toFun (Classical.choose (Classical.choose_spec (hrep r)))
    have hyEq : ∀ r : Fin n, dirLimIn D i (y r) = g (p.toFun (stdBasis R n r)) := by
      intro r
      dsimp [y]
      rw [dirLimIn_map]
      exact Classical.choose_spec (Classical.choose_spec (hrep r))
    let h₀ : RHom (freeMod R n) (D.obj i) := freeModLift y
    have h₀_compat : ∀ x : (freeMod R n).Carrier,
        dirLimIn D i (h₀.toFun x) = g (p.toFun x) := by
      intro x
      have hadd_g : ∀ (a b : F.Carrier) (u v : (D.obj i).Carrier),
          dirLimIn D i u = g a → dirLimIn D i v = g b →
          dirLimIn D i ((D.obj i).add u v) = g (F.add a b) := by
        intro a b u v hu hv
        obtain ⟨j, a', b', ha', hb', hab'⟩ := hgAdd a b
        rw [← hab']
        exact (dirLim_add_compat D u v a' b' (ha'.trans hu.symm) (hb'.trans hv.symm)).symm
      have hsmul_g : ∀ (r : R) (a : F.Carrier) (u : (D.obj i).Carrier),
          dirLimIn D i u = g a → dirLimIn D i ((D.obj i).smul r u) = g (F.smul r a) := by
        intro r a u hu
        obtain ⟨j, a', ha', hra'⟩ := hgSmul r a
        rw [← hra']
        exact (dirLim_smul_compat D r u a' (ha'.trans hu.symm)).symm
      have hzero_g : dirLimIn D i (D.obj i).zero = g F.zero := by
        -- Use `g (0 • x) = 0 • g x` for any `x`!
        obtain ⟨j, a', ha', hra'⟩ := hgSmul 0 F.zero
        rw [mod_zero_smul F] at hra'
        rw [mod_zero_smul (D.obj j)] at hra'
        rw [← hra']
        exact Quotient.sound ⟨(D.directed i j).choose,
          (D.directed i j).choose_spec.1, (D.directed i j).choose_spec.2,
          by rw [rhom_map_zero, rhom_map_zero]⟩
      have hsum : ∀ {k : Nat} (u : Fin k → (D.obj i).Carrier) (v : Fin k → F.Carrier),
          (∀ r, dirLimIn D i (u r) = g (v r)) →
          dirLimIn D i (modSum (D.obj i) u) = g (modSum F v) := by
        intro k
        induction k with
        | zero => intro _ _ _; exact hzero_g
        | succ k ih =>
          intro u v huv
          simp only [modSum]
          exact hadd_g _ _ _ _ (ih (fun r => u r.castSucc) (fun r => v r.castSucc) (fun r => huv r.castSucc))
            (huv ⟨k, Nat.lt_succ_self k⟩)
      have hpx : p.toFun x = modSum F (fun r => p.toFun ((freeMod R n).smul (x r) (stdBasis R n r))) := by
        rw [← rhom_map_modSum p, ← freeMod_expand x]
      rw [hpx]
      change dirLimIn D i (modSum (D.obj i) (fun r => (D.obj i).smul (x r) (y r))) = _
      apply hsum
      intro r
      rw [p.map_smul]
      exact hsmul_g (x r) (p.toFun (stdBasis R n r)) (y r) (hyEq r)
    -- Kill `h₀ (f e'_s)` for each `s : Fin m` at some `k_s ≥ i`.
    have hkill : ∀ s : Fin m, ∃ (k : I) (hik : D.le i k),
        (D.map hik).toFun (h₀.toFun (f.toFun (stdBasis R m s))) = (D.obj k).zero := by
      intro s
      have h0 : p.toFun (f.toFun (stdBasis R m s)) = F.zero :=
        (hpKer _).mpr ⟨stdBasis R m s, rfl⟩
      have heq : dirLimIn D i (h₀.toFun (f.toFun (stdBasis R m s))) = dirLimIn D i (D.obj i).zero := by
        rw [h₀_compat, h0]
        obtain ⟨j, a', _, hra'⟩ := hgSmul 0 F.zero
        rw [mod_zero_smul F, mod_zero_smul (D.obj j)] at hra'
        rw [← hra']
        exact Quotient.sound ⟨(D.directed j i).choose,
          (D.directed j i).choose_spec.1, (D.directed j i).choose_spec.2,
          by rw [rhom_map_zero, rhom_map_zero]⟩
      obtain ⟨k, h1, h2, hk⟩ := (dirLimIn_eq_iff D i i _ _).mp heq
      rw [rhom_map_zero] at hk
      exact ⟨k, h1, hk⟩
    let kIdx : Fin m → I := fun s => Classical.choose (hkill s)
    obtain ⟨k', hk'⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed kIdx
    obtain ⟨k, hik, hk'k⟩ := D.directed i k'
    let h₁ : RHom (freeMod R n) (D.obj k) := rhom_comp_apply (D.map hik) h₀
    have h₁_van : ∀ z : (freeMod R m).Carrier, h₁.toFun (f.toFun z) = (D.obj k).zero := by
      intro z
      let hzero_hom : RHom (freeMod R m) (D.obj k) :=
        { toFun := fun _ => (D.obj k).zero
          map_add := fun _ _ => ((D.obj k).add_zero _).symm
          map_smul := fun r _ => (mod_smul_zero (D.obj k) r).symm }
      refine freeMod_hom_eq (rhom_comp_apply h₁ f) hzero_hom (fun s => ?_) z
      have hspec := Classical.choose_spec (hkill s)
      have hle_s : D.le (kIdx s) k := D.le_trans (hk' s) hk'k
      change (D.map hik).toFun (h₀.toFun (f.toFun (stdBasis R m s))) = (D.obj k).zero
      calc
        (D.map hik).toFun (h₀.toFun (f.toFun (stdBasis R m s)))
          = (D.map (D.le_trans (Classical.choose hspec) hle_s)).toFun
              (h₀.toFun (f.toFun (stdBasis R m s))) := rfl
        _ = (D.map hle_s).toFun ((D.map (Classical.choose hspec)).toFun
              (h₀.toFun (f.toFun (stdBasis R m s)))) := (D.map_comp _ _ _).symm
        _ = (D.map hle_s).toFun (D.obj (kIdx s)).zero := by rw [Classical.choose_spec hspec]
        _ = (D.obj k).zero := rhom_map_zero _
    have h₁_wd : ∀ x₁ x₂ : (freeMod R n).Carrier,
        p.toFun x₁ = p.toFun x₂ → h₁.toFun x₁ = h₁.toFun x₂ := by
      intro x₁ x₂ hpx
      have hker : p.toFun ((freeMod R n).add x₁ ((freeMod R n).neg x₂)) = F.zero := by
        rw [p.map_add, rhom_map_neg, hpx, F.add_neg]
      obtain ⟨z, hz⟩ := (hpKer _).mp hker
      apply (mod_sub_eq_zero_iff (D.obj k) _ _).mp
      rw [← rhom_map_neg, ← h₁.map_add, ← hz]
      exact h₁_van z
    let pre : F.Carrier → (freeMod R n).Carrier := fun y => Classical.choose (hpSurj y)
    have hpre : ∀ y, p.toFun (pre y) = y := fun y => Classical.choose_spec (hpSurj y)
    let h : RHom F (D.obj k) :=
      { toFun := fun y => h₁.toFun (pre y)
        map_add := fun y₁ y₂ => by
          rw [← h₁.map_add]
          apply h₁_wd
          rw [p.map_add, hpre (F.add y₁ y₂), hpre y₁, hpre y₂]
        map_smul := fun r y => by
          rw [← h₁.map_smul]
          apply h₁_wd
          rw [p.map_smul, hpre (F.smul r y), hpre y] }
    refine ⟨k, h, fun y => ?_⟩
    dsimp [h, h₁, rhom_comp_apply]
    rw [dirLimIn_map, h₀_compat, hpre y]
  · -- Injectivity: equalize `g₁, g₂ : F -> D.obj i` at some `k ≥ i`.
    intro i g₁ g₂ hEq
    have hbasis : ∀ r : Fin n, ∃ (k : I) (hik : D.le i k),
        (D.map hik).toFun (g₁.toFun (p.toFun (stdBasis R n r))) =
        (D.map hik).toFun (g₂.toFun (p.toFun (stdBasis R n r))) := by
      intro r
      obtain ⟨k, h1, h2, hk⟩ := (dirLimIn_eq_iff D i i _ _).mp (hEq (p.toFun (stdBasis R n r)))
      exact ⟨k, h1, hk⟩
    let kIdx : Fin n → I := fun r => Classical.choose (hbasis r)
    obtain ⟨k', hk'⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed kIdx
    obtain ⟨k, hik, hk'k⟩ := D.directed i k'
    refine ⟨k, hik, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hpSurj y
    exact freeMod_hom_eq (rhom_comp_apply (rhom_comp_apply (D.map hik) g₁) p)
      (rhom_comp_apply (rhom_comp_apply (D.map hik) g₂) p) (fun r => by
        have hspec := Classical.choose_spec (hbasis r)
        have hle_r : D.le (kIdx r) k := D.le_trans (hk' r) hk'k
        change (D.map hik).toFun (g₁.toFun (p.toFun (stdBasis R n r))) =
               (D.map hik).toFun (g₂.toFun (p.toFun (stdBasis R n r)))
        calc
          (D.map hik).toFun (g₁.toFun (p.toFun (stdBasis R n r)))
            = (D.map (D.le_trans (Classical.choose hspec) hle_r)).toFun _ := rfl
          _ = (D.map hle_r).toFun ((D.map (Classical.choose hspec)).toFun _) := (D.map_comp _ _ _).symm
          _ = (D.map hle_r).toFun ((D.map (Classical.choose hspec)).toFun _) := by
                rw [Classical.choose_spec hspec]
          _ = (D.map (D.le_trans (Classical.choose hspec) hle_r)).toFun _ := D.map_comp _ _ _
          _ = (D.map hik).toFun (g₂.toFun (p.toFun (stdBasis R n r))) := rfl) x

/-- Linear span of a finite tuple `gens : Fin n -> M.Carrier` as a submodule of `M`. -/
private def spanTuple {R : Type u} [CommRing R] (M : RMod.{u} R) {n : Nat}
    (gens : Fin n → M.Carrier) : Submod M where
  mem x := ∃ c : Fin n → R, x = modSum M (fun i => M.smul (c i) (gens i))
  zero_mem := ⟨fun _ => 0, by
    rw [modSum_congr M (fun i => mod_zero_smul M (gens i)), modSum_zero]⟩
  add_mem := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨fun i => c₁ i + c₂ i, by
    rw [h₁, h₂, ← modSum_add M]
    apply modSum_congr M
    intro i; exact (M.add_smul (c₁ i) (c₂ i) (gens i)).symm⟩
  neg_mem := fun ⟨c, hc⟩ => ⟨fun i => -c i, by
    rw [hc, ← modSum_neg M]
    apply modSum_congr M
    intro i
    apply mod_add_left_cancel M (x := M.smul (c i) (gens i))
    rw [M.add_neg, ← M.add_smul, add_neg_cancel, mod_zero_smul]⟩
  smul_mem := fun r _ ⟨c, hc⟩ => ⟨fun i => r * c i, by
    rw [hc, ← modSum_smul M]
    apply modSum_congr M
    intro i; exact (M.mul_smul r (c i) (gens i)).symm⟩

/-- Linear span of a list `L : List M.Carrier` as a submodule of `M`. -/
private def spanList {R : Type u} [CommRing R] (M : RMod.{u} R) (L : List M.Carrier) :
    Submod M :=
  spanTuple M (fun i : Fin L.length => L[i])

private theorem mem_spanTuple_gen {R : Type u} [CommRing R] (M : RMod.{u} R) {n : Nat}
    (gens : Fin n → M.Carrier) (i : Fin n) :
    (spanTuple M gens).mem (gens i) := by
  refine ⟨stdBasis R n i, ?_⟩
  rw [modSum_single M i]
  · change gens i = M.smul (if i = i then 1 else 0) (gens i)
    rw [if_pos rfl, M.one_smul]
  · intro j hj
    change M.smul (if j = i then 1 else 0) (gens j) = M.zero
    rw [if_neg hj, mod_zero_smul]

private theorem mem_spanList_of_mem {R : Type u} [CommRing R] (M : RMod.{u} R)
    {L : List M.Carrier} {x : M.Carrier} (hx : x ∈ L) :
    (spanList M L).mem x := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    cases hx with
    | head =>
      simpa [spanList] using mem_spanTuple_gen M (fun i : Fin (x :: t).length => (x :: t)[i])
        ⟨0, Nat.zero_lt_succ _⟩
    | tail _ hmem =>
      obtain ⟨c, hc⟩ := ih hmem
      refine ⟨fun i : Fin (t.length + 1) =>
        if h : i.val = 0 then 0 else c ⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
      -- Prove via general list-cons expansion
      have hcons : ∀ {m : Nat} (f : Fin (m + 1) → M.Carrier),
          modSum M f = M.add (f ⟨0, Nat.zero_lt_succ m⟩) (modSum M (fun i : Fin m => f i.succ)) := by
        intro m
        induction m with
        | zero => intro f; simp [modSum, M.zero_add, M.add_zero]
        | succ m ihm =>
          intro f
          change M.add (modSum M (fun i => f i.castSucc)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
            M.add (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (M.add (modSum M (fun i : Fin m => f i.castSucc.succ)) (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
          rw [ihm (fun i => f i.castSucc), M.add_assoc]
          rfl
      rw [hcons]
      simp only [↓reduceDIte, mod_zero_smul, M.zero_add]
      rw [hc]
      apply modSum_congr M
      intro i
      simp

private theorem spanList_mono {R : Type u} [CommRing R] (M : RMod.{u} R)
    {L₁ L₂ : List M.Carrier} (hsub : ∀ x ∈ L₁, (spanList M L₂).mem x) :
    ∀ x, (spanList M L₁).mem x → (spanList M L₂).mem x := by
  intro x ⟨c, hc⟩
  rw [hc]
  have hsum : ∀ {m : Nat} (f : Fin m → M.Carrier),
      (∀ i, (spanList M L₂).mem (f i)) → (spanList M L₂).mem (modSum M f) := by
    intro m
    induction m with
    | zero => intro _ _; exact (spanList M L₂).zero_mem
    | succ m ih =>
      intro f hf
      exact (spanList M L₂).add_mem (ih (fun i => f i.castSucc) (fun i => hf i.castSucc))
        (hf ⟨m, Nat.lt_succ_self m⟩)
  apply hsum
  intro i
  exact (spanList M L₂).smul_mem (c i) (hsub L₁[i] (List.getElem_mem i.isLt))

/-- Submodule `S <= M` bundled as an `RMod R`. -/
private def submodAsMod {R : Type u} [CommRing R] (M : RMod.{u} R) (S : Submod M) :
    RMod.{u} R where
  Carrier := { x : M.Carrier // S.mem x }
  add x y := ⟨M.add x.val y.val, S.add_mem x.property y.property⟩
  zero := ⟨M.zero, S.zero_mem⟩
  neg x := ⟨M.neg x.val, S.neg_mem x.property⟩
  smul r x := ⟨M.smul r x.val, S.smul_mem r x.property⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (M.zero_add x.val)
  add_zero x := Subtype.ext (M.add_zero x.val)
  add_neg x := Subtype.ext (M.add_neg x.val)
  add_comm x y := Subtype.ext (M.add_comm x.val y.val)
  one_smul x := Subtype.ext (M.one_smul x.val)
  mul_smul r s x := Subtype.ext (M.mul_smul r s x.val)
  smul_add r x y := Subtype.ext (M.smul_add r x.val y.val)
  add_smul r s x := Subtype.ext (M.add_smul r s x.val)

private theorem compact_implies_fp {R : Type u} [CommRing R] (F : RMod.{u} R)
    (hcomp : IsCompactMod F) : IsFinitelyPresented F := by
  -- Step 1: `F` is the directed colimit of its finitely generated submodules `spanList F L`.
  let fgSys : DirSystem.{u} R (List F.Carrier) :=
    { le := fun L₁ L₂ => ∀ x, (spanList F L₁).mem x → (spanList F L₂).mem x
      nonempty := ⟨[]⟩
      le_refl := fun _ _ h => h
      le_trans := fun h1 h2 x hx => h2 x (h1 x hx)
      directed := fun L₁ L₂ => ⟨L₁ ++ L₂,
        spanList_mono F (fun x hx => mem_spanList_of_mem F (List.mem_append_left L₂ hx)),
        spanList_mono F (fun x hx => mem_spanList_of_mem F (List.mem_append_right L₁ hx))⟩
      obj := fun L => submodAsMod F (spanList F L)
      map := fun h =>
        { toFun := fun x => ⟨x.val, h x.val x.property⟩
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  let gFG : F.Carrier → Quotient (dirLimSetoid fgSys) :=
    fun x => dirLimIn fgSys [x] ⟨x, mem_spanList_of_mem F (List.mem_cons_self)⟩
  have hgFG_eq : ∀ (L : List F.Carrier) (x : (fgSys.obj L).Carrier),
      dirLimIn fgSys L x = gFG x.val := by
    intro L x
    apply (dirLimIn_eq_iff fgSys L [x.val] _ _).mpr
    refine ⟨x.val :: L,
      spanList_mono F (fun y hy => mem_spanList_of_mem F (List.mem_cons_of_mem x.val hy)),
      spanList_mono F (fun y hy => by
        cases hy with
        | head => exact mem_spanList_of_mem F List.mem_cons_self
        | tail _ h => cases h),
      rfl⟩
  obtain ⟨L₀, hFG, hhFG⟩ := (hcomp (List F.Carrier) fgSys).1 gFG
    (fun x y => by
      refine ⟨[x, y],
        ⟨x, mem_spanList_of_mem F List.mem_cons_self⟩,
        ⟨y, mem_spanList_of_mem F (List.mem_cons_of_mem x List.mem_cons_self)⟩,
        hgFG_eq _ _, hgFG_eq _ _, hgFG_eq _ _⟩)
    (fun r x => by
      refine ⟨[x], ⟨x, mem_spanList_of_mem F List.mem_cons_self⟩,
        hgFG_eq _ _, hgFG_eq _ _⟩)
  -- Every `x : F.Carrier` lies in `spanList F L₀`!
  have hF_fg : ∀ x : F.Carrier, (spanList F L₀).mem x := by
    intro x
    have heq := hhFG x
    obtain ⟨L', _, _, hval⟩ := (dirLimIn_eq_iff fgSys L₀ [x] _ _).mp heq
    have hxEq : (hFG.toFun x).val = x := congrArg Subtype.val hval
    rw [← hxEq]
    exact (hFG.toFun x).property
  let n : Nat := L₀.length
  let p : RHom (freeMod R n) F := freeModLift (fun i : Fin n => L₀[i])
  have hpSurj : ∀ y : F.Carrier, ∃ x : Fin n → R, p.toFun x = y := by
    intro y
    obtain ⟨c, hc⟩ := hF_fg y
    exact ⟨c, hc.symm⟩
  -- Step 2: `F = R^n / ker p` is the directed colimit of `R^n / spanList (R^n) L` over `L ⊆ ker p`.
  let KerElem := { v : (freeMod R n).Carrier // p.toFun v = F.zero }
  let subOfList : List KerElem → Submod (freeMod R n) :=
    fun L => spanList (freeMod R n) (L.map Subtype.val)
  have hsub_ker : ∀ (L : List KerElem) (v : (freeMod R n).Carrier),
      (subOfList L).mem v → p.toFun v = F.zero := by
    intro L v ⟨c, hc⟩
    rw [hc, rhom_map_modSum]
    trans (modSum F (fun _ : Fin (L.map Subtype.val).length => F.zero))
    · apply modSum_congr F
      intro i
      rw [p.map_smul]
      have hmem : (L.map Subtype.val)[i] ∈ L.map Subtype.val := List.getElem_mem i.isLt
      have hzero : p.toFun (L.map Subtype.val)[i] = F.zero := by
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
        rw [← hu]; exact u.property
      rw [hzero, mod_smul_zero]
    · exact modSum_zero F
  let quotMap : ∀ {L₁ L₂ : List KerElem},
      (∀ v, (subOfList L₁).mem v → (subOfList L₂).mem v) →
      RHom (quotMod (freeMod R n) (subOfList L₁)) (quotMod (freeMod R n) (subOfList L₂)) :=
    fun {L₁ L₂} hle =>
      { toFun := Quotient.lift (fun v => Quotient.mk (quotSetoid (freeMod R n) (subOfList L₂)) v)
          (fun _ _ h => Quotient.sound (hle _ h))
        map_add := fun x y => Quotient.inductionOn₂ x y (fun _ _ => rfl)
        map_smul := fun r x => Quotient.inductionOn x (fun _ => rfl) }
  let qSys : DirSystem.{u} R (List KerElem) :=
    { le := fun L₁ L₂ => ∀ v, (subOfList L₁).mem v → (subOfList L₂).mem v
      nonempty := ⟨[]⟩
      le_refl := fun _ _ h => h
      le_trans := fun h1 h2 v hv => h2 v (h1 v hv)
      directed := fun L₁ L₂ => ⟨L₁ ++ L₂,
        spanList_mono (freeMod R n) (fun x hx => by
          rw [List.map_append]
          exact mem_spanList_of_mem (freeMod R n) (List.mem_append_left _ hx)),
        spanList_mono (freeMod R n) (fun x hx => by
          rw [List.map_append]
          exact mem_spanList_of_mem (freeMod R n) (List.mem_append_right _ hx))⟩
      obj := fun L => quotMod (freeMod R n) (subOfList L)
      map := fun h => quotMap h
      map_id := fun L x => Quotient.inductionOn x (fun _ => rfl)
      map_comp := fun _ _ x => Quotient.inductionOn x (fun _ => rfl) }
  -- Canonical map `gQ : F -> colim qSys` sending `p x |-> dirLimIn [] [x]`.
  have hcolim_wd : ∀ (L₁ L₂ : List KerElem) (x₁ x₂ : (freeMod R n).Carrier),
      p.toFun x₁ = p.toFun x₂ →
      dirLimIn qSys L₁ (Quotient.mk (quotSetoid (freeMod R n) (subOfList L₁)) x₁) =
      dirLimIn qSys L₂ (Quotient.mk (quotSetoid (freeMod R n) (subOfList L₂)) x₂) := by
    intro L₁ L₂ x₁ x₂ hpx
    let diff : KerElem := ⟨(freeMod R n).add x₁ ((freeMod R n).neg x₂), by
      rw [p.map_add, rhom_map_neg, hpx, F.add_neg]⟩
    apply (dirLimIn_eq_iff qSys L₁ L₂ _ _).mpr
    refine ⟨diff :: (L₁ ++ L₂),
      spanList_mono (freeMod R n) (fun z hz => by
        simp only [List.map_cons, List.map_append]
        exact mem_spanList_of_mem (freeMod R n) (List.mem_cons_of_mem _ (List.mem_append_left _ hz))),
      spanList_mono (freeMod R n) (fun z hz => by
        simp only [List.map_cons, List.map_append]
        exact mem_spanList_of_mem (freeMod R n) (List.mem_cons_of_mem _ (List.mem_append_right _ hz))),
      ?_⟩
    apply Quotient.sound
    change (subOfList (diff :: (L₁ ++ L₂))).mem diff.val
    simp only [subOfList, List.map_cons]
    exact mem_spanList_of_mem (freeMod R n) List.mem_cons_self
  let gQ : F.Carrier → Quotient (dirLimSetoid qSys) := fun y =>
    dirLimIn qSys [] (Quotient.mk (quotSetoid (freeMod R n) (subOfList [])) (Classical.choose (hpSurj y)))
  have hgQ_eq : ∀ (L : List KerElem) (x : (freeMod R n).Carrier),
      dirLimIn qSys L (Quotient.mk (quotSetoid (freeMod R n) (subOfList L)) x) = gQ (p.toFun x) := by
    intro L x
    exact hcolim_wd L [] x (Classical.choose (hpSurj (p.toFun x)))
      (Classical.choose_spec (hpSurj (p.toFun x))).symm
  obtain ⟨L₁, s, hs⟩ := (hcomp (List KerElem) qSys).1 gQ
    (fun y₁ y₂ => by
      obtain ⟨x₁, rfl⟩ := hpSurj y₁
      obtain ⟨x₂, rfl⟩ := hpSurj y₂
      refine ⟨[],
        Quotient.mk (quotSetoid (freeMod R n) (subOfList [])) x₁,
        Quotient.mk (quotSetoid (freeMod R n) (subOfList [])) x₂,
        hgQ_eq [] x₁, hgQ_eq [] x₂, by
          have hadd : F.add (p.toFun x₁) (p.toFun x₂) = p.toFun ((freeMod R n).add x₁ x₂) :=
            (p.map_add x₁ x₂).symm
          rw [hadd]; exact hgQ_eq [] ((freeMod R n).add x₁ x₂)⟩)
    (fun r y => by
      obtain ⟨x, rfl⟩ := hpSurj y
      refine ⟨[], Quotient.mk (quotSetoid (freeMod R n) (subOfList [])) x,
        hgQ_eq [] x, by
          have hsm : F.smul r (p.toFun x) = p.toFun ((freeMod R n).smul r x) :=
            (p.map_smul r x).symm
          rw [hsm]; exact hgQ_eq [] ((freeMod R n).smul r x)⟩)
  -- `qSys.obj L₁` is finitely presented!
  let Q₁ := qSys.obj L₁
  let m₁ : Nat := (L₁.map Subtype.val).length
  let f₁ : RHom (freeMod R m₁) (freeMod R n) :=
    freeModLift (fun i : Fin m₁ => (L₁.map Subtype.val)[i])
  let π₁ : RHom (freeMod R n) Q₁ := quotProj (freeMod R n) (subOfList L₁)
  have hQ₁_fp : IsFinitelyPresented Q₁ := by
    refine ⟨m₁, n, f₁, π₁, fun y => Quotient.inductionOn y (fun x => ⟨x, rfl⟩), fun x => ?_⟩
    constructor
    · intro hx
      have hmem : (subOfList L₁).mem ((freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero)) :=
        Quotient.exact hx
      have hadd0 : (freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero) = x := by
        rw [mod_neg_zero]; exact (freeMod R n).add_zero x
      rw [hadd0] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    · intro ⟨c, hc⟩
      apply Quotient.sound
      change (subOfList L₁).mem ((freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero))
      have hadd0 : (freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero) = x := by
        rw [mod_neg_zero]; exact (freeMod R n).add_zero x
      rw [hadd0]
      exact ⟨c, hc.symm⟩
  -- Induced projection `proj₁ : Q₁ -> F` and endomorphism `s ∘ proj₁ : Q₁ -> Q₁`.
  let proj₁ : RHom Q₁ F :=
    { toFun := Quotient.lift p.toFun (fun x₁ x₂ h => by
        have h0 := hsub_ker L₁ _ h
        rw [p.map_add, rhom_map_neg] at h0
        exact (mod_sub_eq_zero_iff F _ _).mp h0)
      map_add := fun x y => Quotient.inductionOn₂ x y (fun a b => p.map_add a b)
      map_smul := fun r x => Quotient.inductionOn x (fun a => p.map_smul r a) }
  let idQ₁ : RHom Q₁ Q₁ :=
    { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  have heqColim : ∀ y : Q₁.Carrier,
      dirLimIn qSys L₁ ((rhom_comp_apply s proj₁).toFun y) = dirLimIn qSys L₁ (idQ₁.toFun y) := by
    intro y
    refine Quotient.inductionOn y (fun x => ?_)
    change dirLimIn qSys L₁ (s.toFun (p.toFun x)) = dirLimIn qSys L₁ (Quotient.mk _ x)
    rw [hs (p.toFun x), hgQ_eq L₁ x]
  obtain ⟨L₂, hL12, hEqL2⟩ := (fp_implies_compact Q₁ hQ₁_fp (List KerElem) qSys).2
    L₁ (rhom_comp_apply s proj₁) idQ₁ heqColim
  -- Now EVERY `v ∈ ker p` belongs to `subOfList L₂`!
  let m₂ : Nat := (L₂.map Subtype.val).length
  let f₂ : RHom (freeMod R m₂) (freeMod R n) :=
    freeModLift (fun i : Fin m₂ => (L₂.map Subtype.val)[i])
  refine ⟨m₂, n, f₂, p, hpSurj, fun x => ?_⟩
  constructor
  · intro hx
    have hq := hEqL2 (Quotient.mk (quotSetoid (freeMod R n) (subOfList L₁)) x)
    change (qSys.map hL12).toFun (s.toFun (p.toFun x)) =
      Quotient.mk (quotSetoid (freeMod R n) (subOfList L₂)) x at hq
    rw [hx, rhom_map_zero, rhom_map_zero] at hq
    have hmem : (subOfList L₂).mem ((freeMod R n).add (freeMod R n).zero ((freeMod R n).neg x)) :=
      Quotient.exact hq
    have h0add : (freeMod R n).add (freeMod R n).zero ((freeMod R n).neg x) = (freeMod R n).neg x :=
      (freeMod R n).zero_add ((freeMod R n).neg x)
    rw [h0add] at hmem
    have hneg := (subOfList L₂).neg_mem hmem
    have hnn : (freeMod R n).neg ((freeMod R n).neg x) = x :=
      funext (fun i => _root_.neg_neg (x i))
    rw [hnn] at hneg
    obtain ⟨c, hc⟩ := hneg
    exact ⟨c, hc.symm⟩
  · intro ⟨c, hc⟩
    exact hsub_ker L₂ x ⟨c, hc.symm⟩

private theorem part1_affine_fp_iff_compact (R : Type u) [CommRing R] (F : RMod.{u} R) :
    IsFinitelyPresented F ↔ IsCompactMod F :=
  ⟨fp_implies_compact F, compact_implies_fp F⟩

/-! ### Section 3: Part 2 — Epimorphism lifting from finitely generated submodules -/

private theorem part2_epi_lift (R : Type u) [CommRing R] (F N : RMod.{u} R) (φ : RHom N F)
    (hfp : IsFinitelyPresented F) (hsurj : ∀ y : F.Carrier, ∃ x : N.Carrier, φ.toFun x = y) :
    ∃ S : Submod N, IsFGSubmod S ∧
      ∀ y : F.Carrier, ∃ x : N.Carrier, S.mem x ∧ φ.toFun x = y := by
  obtain ⟨_, n, _, p, hpSurj, _⟩ := hfp
  let gens : Fin n → N.Carrier := fun i => Classical.choose (hsurj (p.toFun (stdBasis R n i)))
  let S : Submod N := spanTuple N gens
  refine ⟨S, ⟨n, gens, fun i => mem_spanTuple_gen N gens i, fun _ hx => hx⟩, fun y => ?_⟩
  obtain ⟨c, hc⟩ := hpSurj y
  refine ⟨modSum N (fun i => N.smul (c i) (gens i)), ⟨c, rfl⟩, ?_⟩
  have hpc : p.toFun c = modSum F (fun i => p.toFun ((freeMod R n).smul (c i) (stdBasis R n i))) := by
    rw [← rhom_map_modSum p, ← freeMod_expand c]
  rw [rhom_map_modSum, ← hc, hpc]
  apply modSum_congr F
  intro i
  rw [φ.map_smul, p.map_smul, Classical.choose_spec (hsurj (p.toFun (stdBasis R n i)))]


/-! ### Section 4: Part 3 — Cohn's purity theorem and pure-split criterion -/

private theorem pure_implies_lift {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B)
    (hpure : IsPureSubmodule B A) (F : RMod.{u} R) (hfp : IsFinitelyPresented F)
    (g : RHom F (quotMod B A)) :
    ∃ h : RHom F B, ∀ x, (quotProj B A).toFun (h.toFun x) = g.toFun x := by
  obtain ⟨m, n, f, p, hpSurj, hpKer⟩ := hfp
  have hrep : ∀ j : Fin n, ∃ b : B.Carrier,
      (quotProj B A).toFun b = g.toFun (p.toFun (stdBasis R n j)) := fun j =>
    Quotient.exists_rep (g.toFun (p.toFun (stdBasis R n j)))
  let b : Fin n → B.Carrier := fun j => Classical.choose (hrep j)
  have hb : ∀ j : Fin n, (quotProj B A).toFun (b j) = g.toFun (p.toFun (stdBasis R n j)) :=
    fun j => Classical.choose_spec (hrep j)
  let mat : Fin m → Fin n → R := fun i j => f.toFun (stdBasis R m i) j
  let a : Fin m → B.Carrier := fun i => modSum B (fun j => B.smul (mat i j) (b j))
  have hlift_compat : ∀ x : (freeMod R n).Carrier,
      (quotProj B A).toFun ((freeModLift b).toFun x) = g.toFun (p.toFun x) := by
    intro x
    exact freeMod_hom_eq (rhom_comp_apply (quotProj B A) (freeModLift b)) (rhom_comp_apply g p)
      (fun j => by
        change (quotProj B A).toFun ((freeModLift b).toFun (stdBasis R n j)) =
          g.toFun (p.toFun (stdBasis R n j))
        rw [freeModLift_basis, hb j]) x
  have ha : ∀ i : Fin m, A.mem (a i) := by
    intro i
    have hq : (quotProj B A).toFun (a i) = (quotMod B A).zero := by
      have h1 : (quotProj B A).toFun (a i) =
          (quotProj B A).toFun ((freeModLift b).toFun (f.toFun (stdBasis R m i))) := rfl
      rw [h1, hlift_compat]
      have hker : p.toFun (f.toFun (stdBasis R m i)) = F.zero :=
        (hpKer _).mpr ⟨stdBasis R m i, rfl⟩
      rw [hker, rhom_map_zero]
    have hmem : A.mem (B.add (a i) (B.neg B.zero)) := Quotient.exact hq
    rw [mod_neg_zero, B.add_zero] at hmem
    exact hmem
  obtain ⟨a', ha', hsol⟩ := hpure m n mat a ha ⟨b, fun _ => rfl⟩
  let b' : Fin n → B.Carrier := fun j => B.add (b j) (B.neg (a' j))
  let h₀ : RHom (freeMod R n) B := freeModLift b'
  have hb'_eq : ∀ j : Fin n, (quotProj B A).toFun (b' j) = (quotProj B A).toFun (b j) := by
    intro j
    apply Quotient.sound
    change A.mem (B.add (B.add (b j) (B.neg (a' j))) (B.neg (b j)))
    have heq : B.add (B.add (b j) (B.neg (a' j))) (B.neg (b j)) = B.neg (a' j) := by
      calc
        B.add (B.add (b j) (B.neg (a' j))) (B.neg (b j))
          = B.add (B.neg (a' j)) (B.add (b j) (B.neg (b j))) := by
              rw [B.add_comm (b j), B.add_assoc]
        _ = B.add (B.neg (a' j)) B.zero := by rw [B.add_neg]
        _ = B.neg (a' j) := B.add_zero _
    rw [heq]
    exact A.neg_mem (ha' j)
  have h₀_compat : ∀ x : (freeMod R n).Carrier,
      (quotProj B A).toFun (h₀.toFun x) = g.toFun (p.toFun x) := by
    intro x
    exact freeMod_hom_eq (rhom_comp_apply (quotProj B A) h₀) (rhom_comp_apply g p)
      (fun j => by
        change (quotProj B A).toFun (h₀.toFun (stdBasis R n j)) =
          g.toFun (p.toFun (stdBasis R n j))
        rw [freeModLift_basis, hb'_eq j, hb j]) x
  have h₀_van : ∀ z : (freeMod R m).Carrier, h₀.toFun (f.toFun z) = B.zero := by
    intro z
    let hzero_hom : RHom (freeMod R m) B :=
      { toFun := fun _ => B.zero
        map_add := fun _ _ => (B.add_zero B.zero).symm
        map_smul := fun r _ => (mod_smul_zero B r).symm }
    refine freeMod_hom_eq (rhom_comp_apply h₀ f) hzero_hom (fun i => ?_) z
    change modSum B (fun j => B.smul (mat i j) (B.add (b j) (B.neg (a' j)))) = B.zero
    have hsplit : modSum B (fun j => B.smul (mat i j) (B.add (b j) (B.neg (a' j)))) =
        B.add (modSum B (fun j => B.smul (mat i j) (b j)))
              (B.neg (modSum B (fun j => B.smul (mat i j) (a' j)))) := by
      rw [← modSum_neg B, ← modSum_add B]
      apply modSum_congr B
      intro j
      rw [B.smul_add, mod_smul_neg]
    rw [hsplit, hsol i]
    exact B.add_neg (a i)
  have h₀_wd : ∀ x₁ x₂ : (freeMod R n).Carrier,
      p.toFun x₁ = p.toFun x₂ → h₀.toFun x₁ = h₀.toFun x₂ := by
    intro x₁ x₂ hpx
    have hker : p.toFun ((freeMod R n).add x₁ ((freeMod R n).neg x₂)) = F.zero := by
      rw [p.map_add, rhom_map_neg, hpx, F.add_neg]
    obtain ⟨z, hz⟩ := (hpKer _).mp hker
    apply (mod_sub_eq_zero_iff B _ _).mp
    rw [← rhom_map_neg, ← h₀.map_add, ← hz]
    exact h₀_van z
  let pre : F.Carrier → (freeMod R n).Carrier := fun y => Classical.choose (hpSurj y)
  have hpre : ∀ y, p.toFun (pre y) = y := fun y => Classical.choose_spec (hpSurj y)
  let h : RHom F B :=
    { toFun := fun y => h₀.toFun (pre y)
      map_add := fun y₁ y₂ => by
        rw [← h₀.map_add]
        apply h₀_wd
        rw [p.map_add, hpre (F.add y₁ y₂), hpre y₁, hpre y₂]
      map_smul := fun r y => by
        rw [← h₀.map_smul]
        apply h₀_wd
        rw [p.map_smul, hpre (F.smul r y), hpre y] }
  refine ⟨h, fun y => ?_⟩
  change (quotProj B A).toFun (h₀.toFun (pre y)) = g.toFun y
  rw [h₀_compat (pre y), hpre y]

private theorem lift_implies_pure {R : Type u} [CommRing R] (B : RMod.{u} R) (A : Submod B)
    (hlift : ∀ (F : RMod.{u} R), IsFinitelyPresented F →
      ∀ g : RHom F (quotMod B A),
        ∃ h : RHom F B, ∀ x, (quotProj B A).toFun (h.toFun x) = g.toFun x) :
    IsPureSubmodule B A := by
  intro m n mat a ha ⟨b, hb⟩
  let row : Fin m → (freeMod R n).Carrier := fun i => mat i
  let f : RHom (freeMod R m) (freeMod R n) := freeModLift row
  let K : Submod (freeMod R n) := spanTuple (freeMod R n) row
  let F : RMod.{u} R := quotMod (freeMod R n) K
  let p : RHom (freeMod R n) F := quotProj (freeMod R n) K
  have hF_fp : IsFinitelyPresented F := by
    refine ⟨m, n, f, p, fun y => Quotient.inductionOn y (fun x => ⟨x, rfl⟩), fun x => ?_⟩
    constructor
    · intro hx
      have hmem : K.mem ((freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero)) :=
        Quotient.exact hx
      have hadd0 : (freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero) = x := by
        rw [mod_neg_zero]; exact (freeMod R n).add_zero x
      rw [hadd0] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    · intro ⟨c, hc⟩
      apply Quotient.sound
      change K.mem ((freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero))
      have hadd0 : (freeMod R n).add x ((freeMod R n).neg (freeMod R n).zero) = x := by
        rw [mod_neg_zero]; exact (freeMod R n).add_zero x
      rw [hadd0]
      exact ⟨c, hc.symm⟩
  let g₀ : RHom (freeMod R n) (quotMod B A) := rhom_comp_apply (quotProj B A) (freeModLift b)
  have hg₀_van : ∀ x : (freeMod R n).Carrier, K.mem x → g₀.toFun x = (quotMod B A).zero := by
    intro x ⟨c, hc⟩
    rw [hc, rhom_map_modSum]
    trans (modSum (quotMod B A) (fun _ : Fin m => (quotMod B A).zero))
    · apply modSum_congr (quotMod B A)
      intro i
      rw [g₀.map_smul]
      have hgi : g₀.toFun (row i) = (quotMod B A).zero := by
        change (quotProj B A).toFun (modSum B (fun j => B.smul (mat i j) (b j))) = (quotMod B A).zero
        rw [hb i]
        apply Quotient.sound
        change A.mem (B.add (a i) (B.neg B.zero))
        rw [mod_neg_zero, B.add_zero]
        exact ha i
      rw [hgi, mod_smul_zero]
    · exact modSum_zero (quotMod B A)
  let g : RHom F (quotMod B A) :=
    { toFun := Quotient.lift g₀.toFun (fun x₁ x₂ hx => by
        have h0 := hg₀_van _ hx
        rw [g₀.map_add, rhom_map_neg] at h0
        exact (mod_sub_eq_zero_iff (quotMod B A) _ _).mp h0)
      map_add := fun y₁ y₂ => Quotient.inductionOn₂ y₁ y₂ (fun x₁ x₂ => g₀.map_add x₁ x₂)
      map_smul := fun r y => Quotient.inductionOn y (fun x => g₀.map_smul r x) }
  obtain ⟨h, hh⟩ := hlift F hF_fp g
  let a' : Fin n → B.Carrier := fun j => B.add (b j) (B.neg (h.toFun (p.toFun (stdBasis R n j))))
  refine ⟨a', fun j => ?_, fun i => ?_⟩
  · have hq : (quotProj B A).toFun (b j) = (quotProj B A).toFun (h.toFun (p.toFun (stdBasis R n j))) := by
      rw [hh (p.toFun (stdBasis R n j))]
      change (quotProj B A).toFun (b j) = (quotProj B A).toFun ((freeModLift b).toFun (stdBasis R n j))
      rw [freeModLift_basis]
    exact Quotient.exact hq
  · have hsplit : modSum B (fun j => B.smul (mat i j) (a' j)) =
        B.add (modSum B (fun j => B.smul (mat i j) (b j)))
              (B.neg (modSum B (fun j => B.smul (mat i j) (h.toFun (p.toFun (stdBasis R n j)))))) := by
      rw [← modSum_neg B, ← modSum_add B]
      apply modSum_congr B
      intro j
      change B.smul (mat i j) (B.add (b j) (B.neg (h.toFun (p.toFun (stdBasis R n j))))) = _
      rw [B.smul_add, mod_smul_neg]
    rw [hsplit, hb i]
    have hzero : modSum B (fun j => B.smul (mat i j) (h.toFun (p.toFun (stdBasis R n j)))) = B.zero := by
      let hp := rhom_comp_apply h p
      have heq : modSum B (fun j => B.smul (mat i j) (hp.toFun (stdBasis R n j))) = hp.toFun (mat i) := by
        have hmi : mat i = modSum (freeMod R n) (fun j => (freeMod R n).smul (mat i j) (stdBasis R n j)) :=
          freeMod_expand (mat i)
        calc
          modSum B (fun j => B.smul (mat i j) (hp.toFun (stdBasis R n j)))
            = modSum B (fun j => hp.toFun ((freeMod R n).smul (mat i j) (stdBasis R n j))) := by
                apply modSum_congr B; intro j; exact (hp.map_smul _ _).symm
          _ = hp.toFun (modSum (freeMod R n) (fun j => (freeMod R n).smul (mat i j) (stdBasis R n j))) :=
                (rhom_map_modSum hp _).symm
          _ = hp.toFun (mat i) := congrArg hp.toFun hmi.symm
      change modSum B (fun j => B.smul (mat i j) (hp.toFun (stdBasis R n j))) = B.zero
      rw [heq]
      have hpm : p.toFun (mat i) = F.zero := by
        apply Quotient.sound
        change K.mem ((freeMod R n).add (mat i) ((freeMod R n).neg (freeMod R n).zero))
        have hadd0 : (freeMod R n).add (mat i) ((freeMod R n).neg (freeMod R n).zero) = mat i := by
          rw [mod_neg_zero]; exact (freeMod R n).add_zero (mat i)
        rw [hadd0]
        exact mem_spanTuple_gen (freeMod R n) (fun r : Fin m => mat r) i
      change h.toFun (p.toFun (mat i)) = B.zero
      rw [hpm, rhom_map_zero]
    rw [hzero, mod_neg_zero, B.add_zero]

private theorem part3_cohn_purity (R : Type u) [CommRing R] (B : RMod.{u} R) (A : Submod B) :
    (IsPureSubmodule B A ↔
      ∀ (F : RMod.{u} R), IsFinitelyPresented F →
        ∀ g : RHom F (quotMod B A),
          ∃ h : RHom F B, ∀ x, (quotProj B A).toFun (h.toFun x) = g.toFun x) ∧
    (IsPureSubmodule B A → IsFinitelyPresented (quotMod B A) →
      ∃ s : RHom (quotMod B A) B, ∀ y, (quotProj B A).toFun (s.toFun y) = y) := by
  refine ⟨⟨pure_implies_lift B A, lift_implies_pure B A⟩, fun hpure hfp => ?_⟩
  let idQ : RHom (quotMod B A) (quotMod B A) :=
    { toFun := fun y => y, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  exact pure_implies_lift B A hpure (quotMod B A) hfp idQ

/-! ### Section 5: Part 4 — Concentrated scheme hierarchy (Murfet Prop. 75) -/

private theorem semiLinear_map_modSum {R S : Type u} [CommRing R] [CommRing S]
    {ρ : RingHom R S} {M : RMod.{u} R} {N : RMod.{u} S}
    (φ : SemiLinear ρ M N) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      φ.toFun (modSum M f) = modSum N (fun i => φ.toFun (f i))
  | 0, _ => by
    change φ.toFun M.zero = N.zero
    have h : φ.toFun (M.smul 0 M.zero) = N.smul (ρ.toFun 0) (φ.toFun M.zero) :=
      φ.map_smul 0 M.zero
    rw [mod_zero_smul M, ρ.map_zero, mod_zero_smul N] at h
    exact h
  | m + 1, f => by
    change φ.toFun (M.add (modSum M (fun i => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)) =
      N.add (modSum N (fun i => φ.toFun (f i.castSucc))) (φ.toFun (f ⟨m, Nat.lt_succ_self m⟩))
    rw [φ.map_add, semiLinear_map_modSum φ]

private theorem semiLinear_eq_of_surj {R S : Type u} [CommRing R] [CommRing S]
    {ρ : RingHom R S} {M : RMod.{u} R} {N : RMod.{u} S}
    {n : Nat} (p : RHom (freeMod R n) M) (hpSurj : ∀ y, ∃ x, p.toFun x = y)
    (φ ψ : SemiLinear ρ M N)
    (hgen : ∀ r : Fin n, φ.toFun (p.toFun (stdBasis R n r)) = ψ.toFun (p.toFun (stdBasis R n r))) :
    ∀ y : M.Carrier, φ.toFun y = ψ.toFun y := by
  intro y
  obtain ⟨c, rfl⟩ := hpSurj y
  have hpc : p.toFun c = modSum M (fun r => M.smul (c r) (p.toFun (stdBasis R n r))) := by
    have h1 : p.toFun c = modSum M (fun r => p.toFun ((freeMod R n).smul (c r) (stdBasis R n r))) := by
      rw [← rhom_map_modSum p, ← freeMod_expand c]
    rw [h1]
    apply modSum_congr M
    intro r
    exact p.map_smul (c r) (stdBasis R n r)
  rw [hpc, semiLinear_map_modSum φ, semiLinear_map_modSum ψ]
  apply modSum_congr N
  intro r
  rw [φ.map_smul, ψ.map_smul, hgen r]

private theorem part4_scheme_hierarchy (X : AffineCoverScheme.{u}) (F : QCohSheaf.{u} X) :
    (IsGloballyFP F → IsLocallyFP F) ∧
    (IsLocallyFP F → IsCategoricallyFP F) := by
  constructor
  · rintro ⟨m, n, f, p, hC, hO⟩
    exact ⟨fun i => ⟨m, n, f.chart i, p.chart i, hC i⟩,
           fun i j => ⟨m, n, f.ov i j, p.ov i j, hO i j⟩⟩
  · intro hloc I D
    constructor
    · -- Surjectivity: lift `(gC, gO)` to a `QCohHom F (D.obj a)` for some `a : I`.
      intro gC gO hgCAdd hgCSmul hgOAdd hgOSmul hcommL hcommR
      have hliftC : ∀ i : Fin X.d, ∃ (a : I) (h : RHom (F.mod i) ((D.obj a).mod i)),
          ∀ x, @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a (h.toFun x) = gC i x :=
        fun i => (@fp_implies_compact (X.R i) (X.ring i) (F.mod i) (hloc.1 i) I (chartDirSystem D i)).1
          (gC i) (hgCAdd i) (hgCSmul i)
      have hliftO : ∀ i j : Fin X.d, ∃ (a : I) (h : RHom (F.ov i j) ((D.obj a).ov i j)),
          ∀ x, @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a (h.toFun x) = gO i j x :=
        fun i j => (@fp_implies_compact (X.Rov i j) (X.ringOv i j) (F.ov i j) (hloc.2 i j) I (ovDirSystem D i j)).1
          (gO i j) (hgOAdd i j) (hgOSmul i j)
      let idxC : Fin X.d → I := fun i => Classical.choose (hliftC i)
      let idxO : Fin X.d → Fin X.d → I := fun i j => Classical.choose (hliftO i j)
      obtain ⟨aC, haC⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed idxC
      obtain ⟨aO, haO⟩ := directed_fin2 D.le D.nonempty D.le_refl D.le_trans D.directed idxO
      obtain ⟨a₀, haCa0, haOa0⟩ := D.directed aC aO
      let hC₁ : ∀ i : Fin X.d, RHom (F.mod i) ((D.obj a₀).mod i) := fun i =>
        rhom_comp_apply ((D.map (D.le_trans (haC i) haCa0)).chart i)
          (Classical.choose (Classical.choose_spec (hliftC i)))
      let hO₁ : ∀ i j : Fin X.d, RHom (F.ov i j) ((D.obj a₀).ov i j) := fun i j =>
        rhom_comp_apply ((D.map (D.le_trans (haO i j) haOa0)).ov i j)
          (Classical.choose (Classical.choose_spec (hliftO i j)))
      have hhC₁ : ∀ (i : Fin X.d) (x : (F.mod i).Carrier),
          @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a₀ ((hC₁ i).toFun x) = gC i x := by
        intro i x
        exact (@dirLimIn_map (X.R i) (X.ring i) I (chartDirSystem D i) (idxC i) a₀
          (D.le_trans (haC i) haCa0) ((Classical.choose (Classical.choose_spec (hliftC i))).toFun x)).trans
          (Classical.choose_spec (Classical.choose_spec (hliftC i)) x)
      have hhO₁ : ∀ (i j : Fin X.d) (x : (F.ov i j).Carrier),
          @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀ ((hO₁ i j).toFun x) = gO i j x := by
        intro i j x
        exact (@dirLimIn_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) (idxO i j) a₀
          (D.le_trans (haO i j) haOa0) ((Classical.choose (Classical.choose_spec (hliftO i j))).toFun x)).trans
          (Classical.choose_spec (Classical.choose_spec (hliftO i j)) x)
      -- Equalize `commL` on the finite generators of each `F.mod i`.
      have heqL_pt : ∀ (i j : Fin X.d) (x : (F.mod i).Carrier),
          ∃ (b : I) (hab : D.le a₀ b),
            ((D.map hab).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun x)) =
            ((D.map hab).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun x)) := by
        intro i j x
        obtain ⟨c, u, hcu, hcrL⟩ := hcommL i j x
        have hEqC : @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) c u =
            @dirLimIn (X.R i) (X.ring i) I (chartDirSystem D i) a₀ ((hC₁ i).toFun x) :=
          hcu.trans (hhC₁ i x).symm
        obtain ⟨k₁, hck1, ha0k1, hk1⟩ :=
          (@dirLimIn_eq_iff (X.R i) (X.ring i) I (chartDirSystem D i) c a₀ u ((hC₁ i).toFun x)).mp hEqC
        have hEqO : @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀
              ((hO₁ i j).toFun ((F.rL i j).toFun x)) =
            @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀
              (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun x)) := by
          rw [hhO₁ i j ((F.rL i j).toFun x), ← hcrL]
          apply (@dirLimIn_eq_iff (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) c a₀ _ _).mpr
          refine ⟨k₁, hck1, ha0k1, ?_⟩
          change ((D.map hck1).ov i j).toFun (((D.obj c).rL i j).toFun u) =
            ((D.map ha0k1).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun x))
          rw [(D.map hck1).commL, (D.map ha0k1).commL]
          exact congrArg ((D.obj k₁).rL i j).toFun hk1
        obtain ⟨b, hab1, hab2, hb⟩ :=
          (@dirLimIn_eq_iff (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀ a₀ _ _).mp hEqO
        exact ⟨b, hab1, hb⟩
      have heqL_ov : ∀ i j : Fin X.d, ∃ (b : I) (hab : D.le a₀ b),
          ∀ x : (F.mod i).Carrier,
            ((D.map hab).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun x)) =
            ((D.map hab).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun x)) := by
        intro i j
        obtain ⟨_, n, _, p, hpSurj, _⟩ := hloc.1 i
        let gen : Fin n → (F.mod i).Carrier := fun r => p.toFun (stdBasis (X.R i) n r)
        let idx : Fin n → I := fun r => Classical.choose (heqL_pt i j (gen r))
        obtain ⟨b', hb'⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed idx
        obtain ⟨b, ha0b, hb'b⟩ := D.directed a₀ b'
        refine ⟨b, ha0b, ?_⟩
        let φ : SemiLinear (X.resL i j) (F.mod i) ((D.obj b).ov i j) :=
          { toFun := fun x => ((D.map ha0b).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun x))
            map_add := fun x y => by rw [(F.rL i j).map_add, (hO₁ i j).map_add, ((D.map ha0b).ov i j).map_add]
            map_smul := fun r x => by rw [(F.rL i j).map_smul, (hO₁ i j).map_smul, ((D.map ha0b).ov i j).map_smul] }
        let ψ : SemiLinear (X.resL i j) (F.mod i) ((D.obj b).ov i j) :=
          { toFun := fun x => ((D.map ha0b).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun x))
            map_add := fun x y => by
              rw [(hC₁ i).map_add, ((D.obj a₀).rL i j).map_add, ((D.map ha0b).ov i j).map_add]
            map_smul := fun r x => by
              rw [(hC₁ i).map_smul, ((D.obj a₀).rL i j).map_smul, ((D.map ha0b).ov i j).map_smul] }
        exact semiLinear_eq_of_surj p hpSurj φ ψ (fun r => by
          have hspec := Classical.choose_spec (heqL_pt i j (gen r))
          have hle_r : D.le (idx r) b := D.le_trans (hb' r) hb'b
          change ((D.map ha0b).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun (gen r))) =
                 ((D.map ha0b).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun (gen r)))
          calc
            ((D.map ha0b).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun (gen r)))
              = ((D.map (D.le_trans (Classical.choose hspec) hle_r)).ov i j).toFun _ := rfl
            _ = ((D.map hle_r).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) :=
                ((D.map_comp _ _).2 i j _).symm
            _ = ((D.map hle_r).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) := by
                rw [Classical.choose_spec hspec]
            _ = ((D.map (D.le_trans (Classical.choose hspec) hle_r)).ov i j).toFun _ :=
                (D.map_comp _ _).2 i j _
            _ = ((D.map ha0b).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun (gen r))) := rfl)
      -- Equalize `commR` on the finite generators of each `F.mod j`.
      have heqR_pt : ∀ (i j : Fin X.d) (x : (F.mod j).Carrier),
          ∃ (b : I) (hab : D.le a₀ b),
            ((D.map hab).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun x)) =
            ((D.map hab).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun x)) := by
        intro i j x
        obtain ⟨c, u, hcu, hcrR⟩ := hcommR i j x
        have hEqC : @dirLimIn (X.R j) (X.ring j) I (chartDirSystem D j) c u =
            @dirLimIn (X.R j) (X.ring j) I (chartDirSystem D j) a₀ ((hC₁ j).toFun x) :=
          hcu.trans (hhC₁ j x).symm
        obtain ⟨k₁, hck1, ha0k1, hk1⟩ :=
          (@dirLimIn_eq_iff (X.R j) (X.ring j) I (chartDirSystem D j) c a₀ u ((hC₁ j).toFun x)).mp hEqC
        have hEqO : @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀
              ((hO₁ i j).toFun ((F.rR i j).toFun x)) =
            @dirLimIn (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀
              (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun x)) := by
          rw [hhO₁ i j ((F.rR i j).toFun x), ← hcrR]
          apply (@dirLimIn_eq_iff (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) c a₀ _ _).mpr
          refine ⟨k₁, hck1, ha0k1, ?_⟩
          change ((D.map hck1).ov i j).toFun (((D.obj c).rR i j).toFun u) =
            ((D.map ha0k1).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun x))
          rw [(D.map hck1).commR, (D.map ha0k1).commR]
          exact congrArg ((D.obj k₁).rR i j).toFun hk1
        obtain ⟨b, hab1, hab2, hb⟩ :=
          (@dirLimIn_eq_iff (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀ a₀ _ _).mp hEqO
        exact ⟨b, hab1, hb⟩
      have heqR_ov : ∀ i j : Fin X.d, ∃ (b : I) (hab : D.le a₀ b),
          ∀ x : (F.mod j).Carrier,
            ((D.map hab).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun x)) =
            ((D.map hab).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun x)) := by
        intro i j
        obtain ⟨_, n, _, p, hpSurj, _⟩ := hloc.1 j
        let gen : Fin n → (F.mod j).Carrier := fun r => p.toFun (stdBasis (X.R j) n r)
        let idx : Fin n → I := fun r => Classical.choose (heqR_pt i j (gen r))
        obtain ⟨b', hb'⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed idx
        obtain ⟨b, ha0b, hb'b⟩ := D.directed a₀ b'
        refine ⟨b, ha0b, ?_⟩
        let φ : SemiLinear (X.resR i j) (F.mod j) ((D.obj b).ov i j) :=
          { toFun := fun x => ((D.map ha0b).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun x))
            map_add := fun x y => by rw [(F.rR i j).map_add, (hO₁ i j).map_add, ((D.map ha0b).ov i j).map_add]
            map_smul := fun r x => by rw [(F.rR i j).map_smul, (hO₁ i j).map_smul, ((D.map ha0b).ov i j).map_smul] }
        let ψ : SemiLinear (X.resR i j) (F.mod j) ((D.obj b).ov i j) :=
          { toFun := fun x => ((D.map ha0b).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun x))
            map_add := fun x y => by
              rw [(hC₁ j).map_add, ((D.obj a₀).rR i j).map_add, ((D.map ha0b).ov i j).map_add]
            map_smul := fun r x => by
              rw [(hC₁ j).map_smul, ((D.obj a₀).rR i j).map_smul, ((D.map ha0b).ov i j).map_smul] }
        exact semiLinear_eq_of_surj p hpSurj φ ψ (fun r => by
          have hspec := Classical.choose_spec (heqR_pt i j (gen r))
          have hle_r : D.le (idx r) b := D.le_trans (hb' r) hb'b
          change ((D.map ha0b).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun (gen r))) =
                 ((D.map ha0b).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun (gen r)))
          calc
            ((D.map ha0b).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun (gen r)))
              = ((D.map (D.le_trans (Classical.choose hspec) hle_r)).ov i j).toFun _ := rfl
            _ = ((D.map hle_r).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) :=
                ((D.map_comp _ _).2 i j _).symm
            _ = ((D.map hle_r).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) := by
                rw [Classical.choose_spec hspec]
            _ = ((D.map (D.le_trans (Classical.choose hspec) hle_r)).ov i j).toFun _ :=
                (D.map_comp _ _).2 i j _
            _ = ((D.map ha0b).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun (gen r))) := rfl)
      -- Collect all `heqL_ov` and `heqR_ov` indices into a single `a ≥ a₀`.
      let idxL : Fin X.d → Fin X.d → I := fun i j => Classical.choose (heqL_ov i j)
      let idxR : Fin X.d → Fin X.d → I := fun i j => Classical.choose (heqR_ov i j)
      obtain ⟨bL, hbL⟩ := directed_fin2 D.le D.nonempty D.le_refl D.le_trans D.directed idxL
      obtain ⟨bR, hbR⟩ := directed_fin2 D.le D.nonempty D.le_refl D.le_trans D.directed idxR
      obtain ⟨bLR, hbLb, hbRb⟩ := D.directed bL bR
      obtain ⟨a, ha0a, hbLRa⟩ := D.directed a₀ bLR
      let h : QCohHom F (D.obj a) :=
        { chart := fun i => rhom_comp_apply ((D.map ha0a).chart i) (hC₁ i)
          ov := fun i j => rhom_comp_apply ((D.map ha0a).ov i j) (hO₁ i j)
          commL := fun i j x => by
            have hspec := Classical.choose_spec (heqL_ov i j)
            have hle : D.le (idxL i j) a := D.le_trans (D.le_trans (hbL i j) hbLb) hbLRa
            change ((D.map ha0a).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun x)) =
              ((D.obj a).rL i j).toFun (((D.map ha0a).chart i).toFun ((hC₁ i).toFun x))
            rw [← (D.map ha0a).commL i j ((hC₁ i).toFun x)]
            calc
              ((D.map ha0a).ov i j).toFun ((hO₁ i j).toFun ((F.rL i j).toFun x))
                = ((D.map (D.le_trans (Classical.choose hspec) hle)).ov i j).toFun _ := rfl
              _ = ((D.map hle).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) :=
                  ((D.map_comp _ _).2 i j _).symm
              _ = ((D.map hle).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) := by
                  rw [Classical.choose_spec hspec x]
              _ = ((D.map (D.le_trans (Classical.choose hspec) hle)).ov i j).toFun _ :=
                  (D.map_comp _ _).2 i j _
              _ = ((D.map ha0a).ov i j).toFun (((D.obj a₀).rL i j).toFun ((hC₁ i).toFun x)) := rfl
          commR := fun i j x => by
            have hspec := Classical.choose_spec (heqR_ov i j)
            have hle : D.le (idxR i j) a := D.le_trans (D.le_trans (hbR i j) hbRb) hbLRa
            change ((D.map ha0a).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun x)) =
              ((D.obj a).rR i j).toFun (((D.map ha0a).chart j).toFun ((hC₁ j).toFun x))
            rw [← (D.map ha0a).commR i j ((hC₁ j).toFun x)]
            calc
              ((D.map ha0a).ov i j).toFun ((hO₁ i j).toFun ((F.rR i j).toFun x))
                = ((D.map (D.le_trans (Classical.choose hspec) hle)).ov i j).toFun _ := rfl
              _ = ((D.map hle).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) :=
                  ((D.map_comp _ _).2 i j _).symm
              _ = ((D.map hle).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) := by
                  rw [Classical.choose_spec hspec x]
              _ = ((D.map (D.le_trans (Classical.choose hspec) hle)).ov i j).toFun _ :=
                  (D.map_comp _ _).2 i j _
              _ = ((D.map ha0a).ov i j).toFun (((D.obj a₀).rR i j).toFun ((hC₁ j).toFun x)) := rfl }
      refine ⟨a, h, fun i x => ?_, fun i j x => ?_⟩
      · exact (@dirLimIn_map (X.R i) (X.ring i) I (chartDirSystem D i) a₀ a ha0a
          ((hC₁ i).toFun x)).trans (hhC₁ i x)
      · exact (@dirLimIn_map (X.Rov i j) (X.ringOv i j) I (ovDirSystem D i j) a₀ a ha0a
          ((hO₁ i j).toFun x)).trans (hhO₁ i j x)
    · -- Injectivity: equalize `h₁, h₂ : QCohHom F (D.obj a)` across all charts and overlaps.
      intro a h₁ h₂ hEqC hEqO
      have heqC : ∀ i : Fin X.d, ∃ (b : I) (hab : D.le a b),
          ∀ x, ((D.map hab).chart i).toFun ((h₁.chart i).toFun x) =
               ((D.map hab).chart i).toFun ((h₂.chart i).toFun x) :=
        fun i => (@fp_implies_compact (X.R i) (X.ring i) (F.mod i) (hloc.1 i) I (chartDirSystem D i)).2
          a (h₁.chart i) (h₂.chart i) (hEqC i)
      have heqO : ∀ i j : Fin X.d, ∃ (b : I) (hab : D.le a b),
          ∀ x, ((D.map hab).ov i j).toFun ((h₁.ov i j).toFun x) =
               ((D.map hab).ov i j).toFun ((h₂.ov i j).toFun x) :=
        fun i j => (@fp_implies_compact (X.Rov i j) (X.ringOv i j) (F.ov i j) (hloc.2 i j) I (ovDirSystem D i j)).2
          a (h₁.ov i j) (h₂.ov i j) (hEqO i j)
      let idxC : Fin X.d → I := fun i => Classical.choose (heqC i)
      let idxO : Fin X.d → Fin X.d → I := fun i j => Classical.choose (heqO i j)
      obtain ⟨bC, hbC⟩ := directed_fin D.le D.nonempty D.le_refl D.le_trans D.directed idxC
      obtain ⟨bO, hbO⟩ := directed_fin2 D.le D.nonempty D.le_refl D.le_trans D.directed idxO
      obtain ⟨bCO, hbCb, hbOb⟩ := D.directed bC bO
      obtain ⟨b, hab, hbCOb⟩ := D.directed a bCO
      refine ⟨b, hab, fun i x => ?_, fun i j x => ?_⟩
      · have hspec := Classical.choose_spec (heqC i)
        have hle : D.le (idxC i) b := D.le_trans (D.le_trans (hbC i) hbCb) hbCOb
        calc
          ((D.map hab).chart i).toFun ((h₁.chart i).toFun x)
            = ((D.map (D.le_trans (Classical.choose hspec) hle)).chart i).toFun _ := rfl
          _ = ((D.map hle).chart i).toFun (((D.map (Classical.choose hspec)).chart i).toFun _) :=
              ((D.map_comp _ _).1 i _).symm
          _ = ((D.map hle).chart i).toFun (((D.map (Classical.choose hspec)).chart i).toFun _) := by
              rw [Classical.choose_spec hspec x]
          _ = ((D.map (D.le_trans (Classical.choose hspec) hle)).chart i).toFun _ :=
              (D.map_comp _ _).1 i _
          _ = ((D.map hab).chart i).toFun ((h₂.chart i).toFun x) := rfl
      · have hspec := Classical.choose_spec (heqO i j)
        have hle : D.le (idxO i j) b := D.le_trans (D.le_trans (hbO i j) hbOb) hbCOb
        calc
          ((D.map hab).ov i j).toFun ((h₁.ov i j).toFun x)
            = ((D.map (D.le_trans (Classical.choose hspec) hle)).ov i j).toFun _ := rfl
          _ = ((D.map hle).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) :=
              ((D.map_comp _ _).2 i j _).symm
          _ = ((D.map hle).ov i j).toFun (((D.map (Classical.choose hspec)).ov i j).toFun _) := by
              rw [Classical.choose_spec hspec x]
          _ = ((D.map (D.le_trans (Classical.choose hspec) hle)).ov i j).toFun _ :=
              (D.map_comp _ _).2 i j _
          _ = ((D.map hab).ov i j).toFun ((h₂.ov i j).toFun x) := rfl


/-! ### Section 6: Part 5 — Strict separation `(ii) =/=> (i)` via `O_{P^1}(-1)` on `P^1_Z` -/

/-- Finite integer-interval sum `sum_{k=0}^{n-1} h(lo + k)`. -/
private def intSum (lo : Int) : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n + 1, h => intSum lo n h + h (lo + (n : Int))

private theorem intSum_congr (lo : Int) (n : Nat) (f g : Int → Int)
    (h : ∀ k : Nat, k < n → f (lo + (k : Int)) = g (lo + (k : Int))) :
    intSum lo n f = intSum lo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem intSum_zero (lo : Int) (n : Nat) (f : Int → Int)
    (h : ∀ k : Nat, k < n → f (lo + (k : Int)) = 0) :
    intSum lo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    omega

private theorem intSum_add (lo : Int) (n : Nat) (f g : Int → Int) :
    intSum lo n (fun j => f j + g j) = intSum lo n f + intSum lo n g := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih]
    omega

private theorem intSum_mul_left (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intSum lo n (fun j => c * f j) = c * intSum lo n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih, Int.mul_add]

private theorem intSum_mul_right (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intSum lo n (fun j => f j * c) = intSum lo n f * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih, Int.add_mul]

private theorem intSum_split (lo : Int) (m n : Nat) (f : Int → Int) :
    intSum lo (m + n) f = intSum lo m f + intSum (lo + (m : Int)) n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [intSum]
    rw [ih]
    have heq : lo + ((m + n : Nat) : Int) = lo + (m : Int) + (n : Int) := by omega
    rw [heq]
    omega

private theorem intSum_shift (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intSum lo n (fun j => f (j + c)) = intSum (lo + c) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih]
    have heq : lo + (n : Int) + c = lo + c + (n : Int) := by omega
    rw [heq]

private theorem intSum_reflect (lo : Int) (n : Nat) (c : Int) (f : Int → Int) :
    intSum lo n (fun j => f (c - j)) = intSum (c - (lo + (n : Int)) + 1) n f := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    have h1 : intSum lo (1 + n) (fun j => f (c - j)) =
        intSum lo 1 (fun j => f (c - j)) + intSum (lo + 1) n (fun j => f (c - j)) :=
      intSum_split lo 1 n (fun j => f (c - j))
    have hcomm : 1 + n = n + 1 := Nat.add_comm 1 n
    rw [← hcomm, h1, ih (lo + 1)]
    have hbase : intSum lo 1 (fun j => f (c - j)) = f (c - lo) := by
      simp only [intSum]
      have h0 : lo + ((0 : Nat) : Int) = lo := by omega
      rw [h0]; omega
    rw [hbase]
    have hlo : c - (lo + 1 + (n : Int)) + 1 = c - (lo + ((n + 1 : Nat) : Int)) + 1 := by omega
    rw [hlo]
    have hlast : c - (lo + ((n + 1 : Nat) : Int)) + 1 + (n : Int) = c - lo := by omega
    have hrhs : intSum (c - (lo + ((n + 1 : Nat) : Int)) + 1) (n + 1) f =
        intSum (c - (lo + ((n + 1 : Nat) : Int)) + 1) n f + f (c - lo) := by
      simp only [intSum]; rw [hlast]
    rw [hcomm, hrhs]
    omega

private theorem intSum_swap (lo₁ : Int) (n₁ : Nat) (lo₂ : Int) (n₂ : Nat) (f : Int → Int → Int) :
    intSum lo₁ n₁ (fun i => intSum lo₂ n₂ (fun j => f i j)) =
    intSum lo₂ n₂ (fun j => intSum lo₁ n₁ (fun i => f i j)) := by
  induction n₁ with
  | zero =>
    simp only [intSum]
    exact (intSum_zero lo₂ n₂ (fun _ => 0) (fun _ _ => rfl)).symm
  | succ n₁ ih =>
    simp only [intSum]
    rw [ih, ← intSum_add]

private theorem intSum_single (lo : Int) (n : Nat) (k : Int) (f : Int → Int)
    (hlo : lo ≤ k) (hhi : k < lo + (n : Int))
    (hzero : ∀ j : Int, lo ≤ j → j < lo + (n : Int) → j ≠ k → f j = 0) :
    intSum lo n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [intSum]
    by_cases hlast : k = lo + (n : Int)
    · subst hlast
      have hz : intSum lo n f = 0 :=
        intSum_zero lo n f (fun j hj => hzero (lo + j) (by omega) (by omega) (by omega))
      rw [hz]; omega
    · have hklt : k < lo + (n : Int) := by omega
      have h1 := ih hklt (fun j hj1 hj2 hne => hzero j hj1 (by omega) hne)
      have h2 : f (lo + (n : Int)) = 0 := hzero (lo + n) (by omega) (by omega) (by omega)
      rw [h1, h2]; omega

private theorem intSum_extend (lo : Int) (n : Nat) (M : Nat) (f : Int → Int)
    (hlo : -(M : Int) ≤ lo) (hhi : lo + (n : Int) ≤ (M : Int) + 1)
    (hsupp : ∀ j : Int, j < lo ∨ lo + (n : Int) ≤ j → f j = 0) :
    intSum lo n f = intSum (-(M : Int)) (2 * M + 1) f := by
  let leftLen : Nat := Int.toNat (lo - (-(M : Int)))
  let rightLen : Nat := Int.toNat ((M : Int) + 1 - (lo + (n : Int)))
  have hleft : -(M : Int) + (leftLen : Int) = lo := by omega
  have htot : leftLen + n + rightLen = 2 * M + 1 := by omega
  rw [← htot, intSum_split, intSum_split, hleft]
  have h1 : intSum (-(M : Int)) leftLen f = 0 :=
    intSum_zero (-(M : Int)) leftLen f (fun k hk => hsupp (-(M : Int) + k) (Or.inl (by omega)))
  have h2 : intSum (-(M : Int) + ((leftLen + n : Nat) : Int)) rightLen f = 0 :=
    intSum_zero _ rightLen f (fun k hk => hsupp _ (Or.inr (by omega)))
  rw [h1, h2]
  omega

private theorem intSum_eq_of_support (lo₁ : Int) (n₁ : Nat) (lo₂ : Int) (n₂ : Nat) (f : Int → Int)
    (h₁ : ∀ j : Int, j < lo₁ ∨ lo₁ + (n₁ : Int) ≤ j → f j = 0)
    (h₂ : ∀ j : Int, j < lo₂ ∨ lo₂ + (n₂ : Int) ≤ j → f j = 0) :
    intSum lo₁ n₁ f = intSum lo₂ n₂ f := by
  let M : Nat := Int.natAbs lo₁ + Int.natAbs lo₂ + n₁ + n₂
  rw [intSum_extend lo₁ n₁ M f (by omega) (by omega) h₁,
      intSum_extend lo₂ n₂ M f (by omega) (by omega) h₂]

noncomputable section

/-- Laurent polynomials `Z[t, t^{-1}]` represented as finitely supported `Int -> Int` functions. -/
private def ZLaurent : Type :=
  { f : Int → Int // ∃ N : Nat, ∀ k : Int, k < -(N : Int) ∨ (N : Int) < k → f k = 0 }

private theorem zlaurent_ext {f g : ZLaurent} (h : ∀ k : Int, f.val k = g.val k) : f = g :=
  Subtype.ext (funext h)

private noncomputable def zlaurent_zero : ZLaurent :=
  ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private noncomputable def zlaurent_one : ZLaurent :=
  ⟨fun k => if k = 0 then 1 else 0, ⟨0, fun k hk => by dsimp only; rw [if_neg]; omega⟩⟩

private noncomputable def zlaurent_add (f g : ZLaurent) : ZLaurent :=
  ⟨fun k => f.val k + g.val k, by
    obtain ⟨Nf, hf⟩ := f.property
    obtain ⟨Ng, hg⟩ := g.property
    refine ⟨Nf + Ng, fun k hk => ?_⟩
    dsimp only; rw [hf k (by omega), hg k (by omega)]; rfl⟩

private noncomputable def zlaurent_neg (f : ZLaurent) : ZLaurent :=
  ⟨fun k => -(f.val k), by
    obtain ⟨Nf, hf⟩ := f.property
    refine ⟨Nf, fun k hk => ?_⟩
    dsimp only; rw [hf k hk]; rfl⟩

private noncomputable def zlaurent_mul (f g : ZLaurent) : ZLaurent :=
  let Nf := Classical.choose f.property
  ⟨fun k => intSum (-(Nf : Int)) (2 * Nf + 1) (fun j => f.val j * g.val (k - j)), by
    have hf := Classical.choose_spec f.property
    obtain ⟨Ng, hg⟩ := g.property
    refine ⟨Nf + Ng, fun k hk => ?_⟩
    apply intSum_zero
    intro r hr
    have hj_lo : -(Nf : Int) ≤ -(Nf : Int) + (r : Int) := by omega
    have hj_hi : -(Nf : Int) + (r : Int) ≤ (Nf : Int) := by omega
    have hkj : k - (-(Nf : Int) + (r : Int)) < -(Ng : Int) ∨ (Ng : Int) < k - (-(Nf : Int) + (r : Int)) := by
      omega
    rw [hg _ hkj, Int.mul_zero]⟩

private theorem zlaurent_mul_eq (f g : ZLaurent) (k : Int) (M : Nat)
    (hM : ∀ j : Int, j < -(M : Int) ∨ (M : Int) < j → f.val j = 0) :
    (zlaurent_mul f g).val k = intSum (-(M : Int)) (2 * M + 1) (fun j => f.val j * g.val (k - j)) := by
  let Nf := Classical.choose f.property
  have hf := Classical.choose_spec f.property
  exact intSum_eq_of_support (-(Nf : Int)) (2 * Nf + 1) (-(M : Int)) (2 * M + 1)
    (fun j => f.val j * g.val (k - j))
    (fun j hj => by rw [hf j (by omega), Int.zero_mul])
    (fun j hj => by rw [hM j (by omega), Int.zero_mul])

private noncomputable instance : Zero ZLaurent := ⟨zlaurent_zero⟩
private noncomputable instance : Add ZLaurent := ⟨zlaurent_add⟩
private noncomputable instance : Neg ZLaurent := ⟨zlaurent_neg⟩

private noncomputable instance : CommRing ZLaurent where
  add := zlaurent_add
  zero := zlaurent_zero
  neg := zlaurent_neg
  mul := zlaurent_mul
  one := zlaurent_one
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := zlaurent_ext (fun k => Int.add_assoc (a.val k) (b.val k) (c.val k))
  zero_add a := zlaurent_ext (fun k => Int.zero_add (a.val k))
  add_zero a := zlaurent_ext (fun k => Int.add_zero (a.val k))
  neg_add_cancel a := zlaurent_ext (fun k => Int.add_left_neg (a.val k))
  add_comm a b := zlaurent_ext (fun k => Int.add_comm (a.val k) (b.val k))
  zero_mul a := zlaurent_ext (fun k => by
    change (zlaurent_mul zlaurent_zero a).val k = 0
    rw [zlaurent_mul_eq zlaurent_zero a k 0 (fun _ _ => rfl)]
    exact intSum_zero 0 1 _ (fun _ _ => Int.zero_mul _))
  mul_zero a := zlaurent_ext (fun k => by
    obtain ⟨Na, ha⟩ := a.property
    change (zlaurent_mul a zlaurent_zero).val k = 0
    rw [zlaurent_mul_eq a zlaurent_zero k Na ha]
    exact intSum_zero _ _ _ (fun _ _ => Int.mul_zero _))
  one_mul a := zlaurent_ext (fun k => by
    change (zlaurent_mul zlaurent_one a).val k = a.val k
    rw [zlaurent_mul_eq zlaurent_one a k 0 (fun j hj => by change (if j = 0 then 1 else 0) = 0; rw [if_neg]; omega)]
    simp only [intSum, zlaurent_one]
    simp)
  mul_one a := zlaurent_ext (fun k => by
    obtain ⟨Na, ha⟩ := a.property
    let M := Na + Int.natAbs k
    change (zlaurent_mul a zlaurent_one).val k = a.val k
    rw [zlaurent_mul_eq a zlaurent_one k M (fun j hj => ha j (by omega))]
    rw [intSum_single (-(M : Int)) (2 * M + 1) k (fun j => a.val j * zlaurent_one.val (k - j))
      (by omega) (by omega)
      (fun j _ _ hne => by
        change a.val j * (if k - j = 0 then 1 else 0) = 0
        rw [if_neg (by omega), Int.mul_zero])]
    change a.val k * (if k - k = 0 then 1 else 0) = a.val k
    rw [Int.sub_self, if_pos rfl, Int.mul_one])
  left_distrib a b c := zlaurent_ext (fun k => by
    obtain ⟨Na, ha⟩ := a.property
    change (zlaurent_mul a (zlaurent_add b c)).val k =
      (zlaurent_mul a b).val k + (zlaurent_mul a c).val k
    rw [zlaurent_mul_eq a (zlaurent_add b c) k Na ha,
        zlaurent_mul_eq a b k Na ha,
        zlaurent_mul_eq a c k Na ha,
        ← intSum_add]
    apply intSum_congr
    intro r _
    exact Int.mul_add (a.val _) (b.val _) (c.val _))
  right_distrib a b c := zlaurent_ext (fun k => by
    obtain ⟨Na, ha⟩ := a.property
    obtain ⟨Nb, hb⟩ := b.property
    let M := Na + Nb
    change (zlaurent_mul (zlaurent_add a b) c).val k =
      (zlaurent_mul a c).val k + (zlaurent_mul b c).val k
    rw [zlaurent_mul_eq (zlaurent_add a b) c k M (fun j hj => by
          change a.val j + b.val j = 0; rw [ha j (by omega), hb j (by omega)]; rfl),
        zlaurent_mul_eq a c k M (fun j hj => ha j (by omega)),
        zlaurent_mul_eq b c k M (fun j hj => hb j (by omega)),
        ← intSum_add]
    apply intSum_congr
    intro r _
    exact Int.add_mul (a.val _) (b.val _) (c.val _))
  mul_comm a b := zlaurent_ext (fun k => by
    obtain ⟨Na, ha⟩ := a.property
    obtain ⟨Nb, hb⟩ := b.property
    let M := Na + Nb + Int.natAbs k
    change (zlaurent_mul a b).val k = (zlaurent_mul b a).val k
    rw [zlaurent_mul_eq a b k M (fun j hj => ha j (by omega)),
        zlaurent_mul_eq b a k M (fun j hj => hb j (by omega))]
    have hcongr : intSum (-(M : Int)) (2 * M + 1) (fun j => a.val j * b.val (k - j)) =
        intSum (-(M : Int)) (2 * M + 1) (fun j => b.val (k - j) * a.val (k - (k - j))) := by
      apply intSum_congr
      intro r _
      have hkk : k - (k - (-(M : Int) + (r : Int))) = -(M : Int) + (r : Int) := by omega
      rw [hkk, Int.mul_comm]
    rw [hcongr, intSum_reflect (-(M : Int)) (2 * M + 1) k (fun u => b.val u * a.val (k - u))]
    exact intSum_eq_of_support _ (2 * M + 1) (-(M : Int)) (2 * M + 1)
      (fun u => b.val u * a.val (k - u))
      (fun u hu => by rw [hb u (by omega), Int.zero_mul])
      (fun u hu => by rw [hb u (by omega), Int.zero_mul]))
  mul_assoc a b c := zlaurent_ext (fun k => by
    obtain ⟨Na, ha⟩ := a.property
    obtain ⟨Nb, hb⟩ := b.property
    let M := Na + Nb
    change (zlaurent_mul (zlaurent_mul a b) c).val k = (zlaurent_mul a (zlaurent_mul b c)).val k
    have hab_supp : ∀ j : Int, j < -(M : Int) ∨ (M : Int) < j → (zlaurent_mul a b).val j = 0 := by
      intro j hj
      rw [zlaurent_mul_eq a b j Na ha]
      apply intSum_zero
      intro r hr
      rw [hb _ (by omega), Int.mul_zero]
    rw [zlaurent_mul_eq (zlaurent_mul a b) c k M hab_supp,
        zlaurent_mul_eq a (zlaurent_mul b c) k Na ha]
    have hlhs : intSum (-(M : Int)) (2 * M + 1) (fun u => (zlaurent_mul a b).val u * c.val (k - u)) =
        intSum (-(M : Int)) (2 * M + 1) (fun u =>
          intSum (-(Na : Int)) (2 * Na + 1) (fun i => a.val i * b.val (u - i) * c.val (k - u))) := by
      apply intSum_congr
      intro r _
      rw [zlaurent_mul_eq a b (-(M : Int) + r) Na ha, ← intSum_mul_right]
    rw [hlhs, intSum_swap]
    apply intSum_congr
    intro r _
    let i : Int := -(Na : Int) + (r : Int)
    rw [zlaurent_mul_eq b c (k - i) Nb hb, ← intSum_mul_left]
    have hshift : intSum (-(M : Int)) (2 * M + 1) (fun u => a.val i * b.val (u - i) * c.val (k - u)) =
        intSum (-(M : Int) - i) (2 * M + 1) (fun j => a.val i * (b.val j * c.val (k - i - j))) := by
      have h1 : intSum (-(M : Int)) (2 * M + 1) (fun u => a.val i * b.val (u - i) * c.val (k - u)) =
          intSum (-(M : Int)) (2 * M + 1) (fun u => a.val i * (b.val (u + (-i)) * c.val (k - i - (u + (-i))))) := by
        apply intSum_congr
        intro s _
        have he1 : -(M : Int) + (s : Int) - i = -(M : Int) + (s : Int) + (-i) := by omega
        have he2 : k - (-(M : Int) + (s : Int)) = k - i - (-(M : Int) + (s : Int) + (-i)) := by omega
        rw [he1, he2, Int.mul_assoc]
      rw [h1, intSum_shift (-(M : Int)) (2 * M + 1) (-i) (fun j => a.val i * (b.val j * c.val (k - i - j)))]
      have hlo : -(M : Int) + (-i) = -(M : Int) - i := by omega
      rw [hlo]
    rw [hshift]
    exact intSum_eq_of_support (-(M : Int) - i) (2 * M + 1) (-(Nb : Int)) (2 * Nb + 1)
      (fun j => a.val i * (b.val j * c.val (k - i - j)))
      (fun j hj => by
        have hbj : b.val j = 0 := hb j (by omega)
        rw [hbj, Int.zero_mul, Int.mul_zero])
      (fun j hj => by
        have hbj : b.val j = 0 := hb j (by omega)
        rw [hbj, Int.zero_mul, Int.mul_zero]))

/-- Polynomial ring `Z[t]` as the subring of `Z[t, t^{-1}]` supported on `k >= 0`. -/
private def ZPoly : Type :=
  { f : ZLaurent // ∀ k : Int, k < 0 → f.val k = 0 }

private theorem zpoly_ext {f g : ZPoly} (h : ∀ k : Int, f.val.val k = g.val.val k) : f = g :=
  Subtype.ext (zlaurent_ext h)

private noncomputable def zpoly_zero : ZPoly := ⟨0, fun _ _ => rfl⟩
private noncomputable def zpoly_add (f g : ZPoly) : ZPoly := ⟨f.val + g.val, fun k hk => by
  change f.val.val k + g.val.val k = 0; rw [f.property k hk, g.property k hk]; rfl⟩
private noncomputable def zpoly_neg (f : ZPoly) : ZPoly := ⟨-f.val, fun k hk => by
  change -(f.val.val k) = 0; rw [f.property k hk]; rfl⟩

private noncomputable instance : Zero ZPoly := ⟨zpoly_zero⟩
private noncomputable instance : Add ZPoly := ⟨zpoly_add⟩
private noncomputable instance : Neg ZPoly := ⟨zpoly_neg⟩

private noncomputable instance : CommRing ZPoly where
  add := zpoly_add
  zero := zpoly_zero
  neg := zpoly_neg
  mul f g := ⟨f.val * g.val, fun k hk => by
    obtain ⟨Nf, hf⟩ := f.val.property
    change (zlaurent_mul f.val g.val).val k = 0
    rw [zlaurent_mul_eq f.val g.val k Nf hf]
    apply intSum_zero
    intro r _
    by_cases hj : -(Nf : Int) + (r : Int) < 0
    · rw [f.property _ hj, Int.zero_mul]
    · rw [g.property _ (by omega), Int.mul_zero]⟩
  one := ⟨1, fun k hk => by change (if k = 0 then 1 else 0) = 0; rw [if_neg]; omega⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Subtype.ext (_root_.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (_root_.zero_add a.val)
  add_zero a := Subtype.ext (_root_.add_zero a.val)
  neg_add_cancel a := Subtype.ext (_root_.neg_add_cancel a.val)
  add_comm a b := Subtype.ext (_root_.add_comm a.val b.val)
  zero_mul a := Subtype.ext (MulZeroClass.zero_mul a.val)
  mul_zero a := Subtype.ext (MulZeroClass.mul_zero a.val)
  one_mul a := Subtype.ext (_root_.one_mul a.val)
  mul_one a := Subtype.ext (_root_.mul_one a.val)
  left_distrib a b c := Subtype.ext (_root_.left_distrib a.val b.val c.val)
  right_distrib a b c := Subtype.ext (_root_.right_distrib a.val b.val c.val)
  mul_comm a b := Subtype.ext (_root_.mul_comm a.val b.val)
  mul_assoc a b c := Subtype.ext (_root_.mul_assoc a.val b.val c.val)

/-- Inclusion `Z[t] -> Z[t, t^{-1}]`. -/
private noncomputable def polyToLaurent : RingHom ZPoly ZLaurent where
  toFun f := f.val
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Inversion `Z[t] -> Z[t, t^{-1}]` sending `p(s)` to `p(t^{-1})`. -/
private noncomputable def zlaurent_rev (f : ZLaurent) : ZLaurent :=
  ⟨fun k => f.val (-k), by
    obtain ⟨Nf, hf⟩ := f.property
    exact ⟨Nf, fun k hk => hf (-k) (by omega)⟩⟩

private noncomputable def polyToLaurentInv : RingHom ZPoly ZLaurent where
  toFun f := zlaurent_rev f.val
  map_zero := zlaurent_ext (fun _ => rfl)
  map_one := zlaurent_ext (fun k => by
    change (if -k = 0 then 1 else 0) = (if k = 0 then 1 else 0)
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [if_neg (by omega), if_neg hk])
  map_add _ _ := zlaurent_ext (fun _ => rfl)
  map_mul f g := zlaurent_ext (fun k => by
    obtain ⟨Nf, hf⟩ := f.val.property
    change (zlaurent_mul f.val g.val).val (-k) = (zlaurent_mul (zlaurent_rev f.val) (zlaurent_rev g.val)).val k
    rw [zlaurent_mul_eq f.val g.val (-k) Nf hf,
        zlaurent_mul_eq (zlaurent_rev f.val) (zlaurent_rev g.val) k Nf (fun j hj => hf (-j) (by omega))]
    have hcongr : intSum (-(Nf : Int)) (2 * Nf + 1) (fun j => f.val.val j * g.val.val (-k - j)) =
        intSum (-(Nf : Int)) (2 * Nf + 1) (fun j => (zlaurent_rev f.val).val (0 - j) * (zlaurent_rev g.val).val (k - (0 - j))) := by
      apply intSum_congr
      intro r _
      change f.val.val _ * g.val.val _ = f.val.val (-(0 - _)) * g.val.val (-(k - (0 - _)))
      have h1 : -(0 - (-(Nf : Int) + (r : Int))) = -(Nf : Int) + (r : Int) := by omega
      have h2 : -(k - (0 - (-(Nf : Int) + (r : Int)))) = -k - (-(Nf : Int) + (r : Int)) := by omega
      rw [h1, h2]
    rw [hcongr, intSum_reflect (-(Nf : Int)) (2 * Nf + 1) 0
      (fun u => (zlaurent_rev f.val).val u * (zlaurent_rev g.val).val (k - u))]
    have hlo : 0 - (-(Nf : Int) + ((2 * Nf + 1 : Nat) : Int)) + 1 = -(Nf : Int) := by omega
    rw [hlo])

/-- The Laurent monomial `t^{-1}` in `Z[t, t^{-1}]`. -/
private noncomputable def tInv : ZLaurent :=
  ⟨fun k => if k = -1 then 1 else 0, ⟨1, fun k hk => by dsimp only; rw [if_neg]; omega⟩⟩

private theorem tInv_mul_val (h : ZLaurent) (k : Int) :
    (tInv * h).val k = h.val (k + 1) := by
  change (zlaurent_mul tInv h).val k = h.val (k + 1)
  rw [zlaurent_mul_eq tInv h k 1 (fun j hj => by change (if j = -1 then 1 else 0) = 0; rw [if_neg]; omega)]
  have h1 := intSum_single (-(1 : Nat)) (2 * 1 + 1) (-1) (fun j => tInv.val j * h.val (k - j))
    (by omega) (by omega)
    (fun j _ _ hne => by change (if j = -1 then 1 else 0) * h.val (k - j) = 0; rw [if_neg hne, Int.zero_mul])
  rw [h1]
  change (if (-1 : Int) = -1 then 1 else 0) * h.val (k - (-1)) = h.val (k + 1)
  rw [if_pos rfl, Int.one_mul]
  have hk : k - (-1) = k + 1 := by omega
  rw [hk]

/-- Projective line `P^1_Z = Spec(Z[t]) cup Spec(Z[t^{-1}])` with overlap `Spec(Z[t, t^{-1}])`. -/
private abbrev p1Rov : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => ZPoly
  | ⟨1, _⟩, ⟨1, _⟩ => ZPoly
  | ⟨0, _⟩, ⟨1, _⟩ => ZLaurent
  | ⟨1, _⟩, ⟨0, _⟩ => ZLaurent

private noncomputable instance p1RingOv : ∀ i j : Fin 2, CommRing (p1Rov i j)
  | ⟨0, _⟩, ⟨0, _⟩ => (inferInstance : CommRing ZPoly)
  | ⟨1, _⟩, ⟨1, _⟩ => (inferInstance : CommRing ZPoly)
  | ⟨0, _⟩, ⟨1, _⟩ => (inferInstance : CommRing ZLaurent)
  | ⟨1, _⟩, ⟨0, _⟩ => (inferInstance : CommRing ZLaurent)

private noncomputable def idRingHom (R : Type u) [CommRing R] : RingHom R R where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

private noncomputable def p1ResL : ∀ i j : Fin 2, @RingHom ZPoly (p1Rov i j) inferInstance (p1RingOv i j)
  | ⟨0, _⟩, ⟨0, _⟩ => idRingHom ZPoly
  | ⟨1, _⟩, ⟨1, _⟩ => idRingHom ZPoly
  | ⟨0, _⟩, ⟨1, _⟩ => polyToLaurent
  | ⟨1, _⟩, ⟨0, _⟩ => polyToLaurent

private noncomputable def p1ResR : ∀ i j : Fin 2, @RingHom ZPoly (p1Rov i j) inferInstance (p1RingOv i j)
  | ⟨0, _⟩, ⟨0, _⟩ => idRingHom ZPoly
  | ⟨1, _⟩, ⟨1, _⟩ => idRingHom ZPoly
  | ⟨0, _⟩, ⟨1, _⟩ => polyToLaurentInv
  | ⟨1, _⟩, ⟨0, _⟩ => polyToLaurentInv

private noncomputable def P1Scheme : AffineCoverScheme.{0} where
  d := 2
  R _ := ZPoly
  ring _ := inferInstance
  Rov := p1Rov
  ringOv := p1RingOv
  resL := p1ResL
  resR := p1ResR

private noncomputable instance (i : Fin 2) : CommRing (P1Scheme.R i) := P1Scheme.ring i
private noncomputable instance (i j : Fin 2) : CommRing (P1Scheme.Rov i j) := P1Scheme.ringOv i j

private noncomputable def idFreeOne : SemiLinear (idRingHom ZPoly) (freeMod ZPoly 1) (freeMod ZPoly 1) where
  toFun v := v
  map_add _ _ := rfl
  map_smul _ _ := rfl

private noncomputable def oMinus1RLOff : SemiLinear polyToLaurent (freeMod ZPoly 1) (freeMod ZLaurent 1) where
  toFun v r := polyToLaurent.toFun (v r)
  map_add _ _ := funext (fun _ => rfl)
  map_smul _ _ := funext (fun _ => rfl)

private noncomputable def oMinus1RROff : SemiLinear polyToLaurentInv (freeMod ZPoly 1) (freeMod ZLaurent 1) where
  toFun v r := tInv * polyToLaurentInv.toFun (v r)
  map_add x y := funext (fun r => by
    change tInv * polyToLaurentInv.toFun (x r + y r) =
      tInv * polyToLaurentInv.toFun (x r) + tInv * polyToLaurentInv.toFun (y r)
    rw [polyToLaurentInv.map_add, _root_.left_distrib])
  map_smul c x := funext (fun r => by
    change tInv * polyToLaurentInv.toFun (c * x r) =
      polyToLaurentInv.toFun c * (tInv * polyToLaurentInv.toFun (x r))
    rw [polyToLaurentInv.map_mul, ← _root_.mul_assoc, _root_.mul_comm tInv, _root_.mul_assoc])

private noncomputable def oMinus1RL : ∀ i j : Fin 2,
    SemiLinear (P1Scheme.resL i j) (freeMod ZPoly 1) (@freeMod (p1Rov i j) (p1RingOv i j) 1)
  | ⟨0, _⟩, ⟨0, _⟩ => idFreeOne
  | ⟨1, _⟩, ⟨1, _⟩ => idFreeOne
  | ⟨0, _⟩, ⟨1, _⟩ => oMinus1RLOff
  | ⟨1, _⟩, ⟨0, _⟩ => oMinus1RLOff

private noncomputable def oMinus1RR : ∀ i j : Fin 2,
    SemiLinear (P1Scheme.resR i j) (freeMod ZPoly 1) (@freeMod (p1Rov i j) (p1RingOv i j) 1)
  | ⟨0, _⟩, ⟨0, _⟩ => idFreeOne
  | ⟨1, _⟩, ⟨1, _⟩ => idFreeOne
  | ⟨0, _⟩, ⟨1, _⟩ => oMinus1RROff
  | ⟨1, _⟩, ⟨0, _⟩ => oMinus1RROff

/-- The twisting sheaf `O_{P^1}(-1)` on `P^1_Z` glued by multiplication by `t^{-1}`. -/
private noncomputable def OMinus1 : QCohSheaf.{0} P1Scheme where
  mod _ := freeMod ZPoly 1
  ov i j := @freeMod (p1Rov i j) (p1RingOv i j) 1
  rL := oMinus1RL
  rR := oMinus1RR

private theorem freeMod_one_fp (R : Type u) [CommRing R] : IsFinitelyPresented (freeMod R 1) := by
  let f : RHom (freeMod R 0) (freeMod R 1) :=
    { toFun := fun _ => (freeMod R 1).zero
      map_add := fun _ _ => ((freeMod R 1).add_zero _).symm
      map_smul := fun r _ => (mod_smul_zero (freeMod R 1) r).symm }
  let p : RHom (freeMod R 1) (freeMod R 1) :=
    { toFun := fun x => x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  refine ⟨0, 1, f, p, fun y => ⟨y, rfl⟩, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨Fin.elim0, hx.symm⟩
  · rintro ⟨_, rfl⟩
    rfl

private theorem part5_strict_separation :
    ∃ (X : AffineCoverScheme.{0}) (F : QCohSheaf.{0} X),
      IsLocallyFP F ∧ IsCategoricallyFP F ∧ ¬ IsGloballyFP F := by
  have hloc : IsLocallyFP OMinus1 :=
    ⟨fun _ => freeMod_one_fp ZPoly,
     fun i j => @freeMod_one_fp (p1Rov i j) (p1RingOv i j)⟩
  have hcat : IsCategoricallyFP OMinus1 := (part4_scheme_hierarchy P1Scheme OMinus1).2 hloc
  refine ⟨P1Scheme, OMinus1, hloc, hcat, ?_⟩
  rintro ⟨m, n, f, p, hC, _⟩
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  -- Show `(p.chart i0).toFun (stdBasis ZPoly n r) = 0` for every `r : Fin n`.
  have hvan : ∀ r : Fin n, (p.chart i0).toFun (stdBasis ZPoly n r) = (freeMod ZPoly 1).zero := by
    intro r
    let e : (freeMod ZPoly n).Carrier := stdBasis ZPoly n r
    have hcommL := p.commL i0 i1 e
    have hcommR := p.commR i0 i1 e
    have hrEq : ((freeSheaf P1Scheme n).rL i0 i1).toFun e =
        ((freeSheaf P1Scheme n).rR i0 i1).toFun e := by
      funext s
      change polyToLaurent.toFun (if s = r then (1 : ZPoly) else 0) =
             polyToLaurentInv.toFun (if s = r then (1 : ZPoly) else 0)
      by_cases hs : s = r
      · rw [if_pos hs, polyToLaurent.map_one, polyToLaurentInv.map_one]
      · rw [if_neg hs, polyToLaurent.map_zero, polyToLaurentInv.map_zero]
    have hglue : (OMinus1.rL i0 i1).toFun ((p.chart i0).toFun e) =
        (OMinus1.rR i0 i1).toFun ((p.chart i1).toFun e) := by
      rw [← hcommL, hrEq, hcommR]
    let u : ZPoly := (p.chart i0).toFun e ⟨0, by decide⟩
    let v : ZPoly := (p.chart i1).toFun e ⟨0, by decide⟩
    have huv : polyToLaurent.toFun u = tInv * polyToLaurentInv.toFun v :=
      congrFun hglue ⟨0, by decide⟩
    funext s
    have hs : s = ⟨0, by decide⟩ := by
      apply Fin.ext; have := s.isLt; omega
    subst hs
    apply zpoly_ext
    intro k
    change u.val.val k = 0
    by_cases hk : k < 0
    · exact u.property k hk
    · have hval := congrArg (fun x : ZLaurent => x.val k) huv
      change u.val.val k = (tInv * polyToLaurentInv.toFun v).val k at hval
      rw [hval, tInv_mul_val]
      change v.val.val (-(k + 1)) = 0
      exact v.property (-(k + 1)) (by omega)
  -- Hence `p.chart i0` is identically zero, contradicting surjectivity!
  let zhom : RHom (freeMod ZPoly n) (freeMod ZPoly 1) :=
    { toFun := fun _ => (freeMod ZPoly 1).zero
      map_add := fun _ _ => ((freeMod ZPoly 1).add_zero _).symm
      map_smul := fun c _ => (mod_smul_zero (freeMod ZPoly 1) c).symm }
  obtain ⟨x, hx⟩ := (hC i0).1 (fun _ => (1 : ZPoly))
  have hx0 : (p.chart i0).toFun x = (freeMod ZPoly 1).zero :=
    freeMod_hom_eq (p.chart i0) zhom hvan x
  rw [hx0] at hx
  have h10 : (0 : ZPoly) = (1 : ZPoly) := congrFun hx ⟨0, by decide⟩
  have h01 : (0 : Int) = (1 : Int) := congrArg (fun f : ZPoly => f.val.val 0) h10
  omega

/-- Complete proof of `OMA.S_mo_95064.main`. -/
private theorem proof_main : type_of% @OMA.S_mo_95064.main :=
  ⟨part1_affine_fp_iff_compact,
   part2_epi_lift,
   part3_cohn_purity,
   part4_scheme_hierarchy,
   part5_strict_separation⟩

end

end OMA.P_mo_95064

theorem OMA.solution : type_of% @OMA.S_mo_95064.main :=
  OMA.P_mo_95064.proof_main
