import OMAStatements.S_mo_486689

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_486689

/-! ### Part 2: The Chu category `Chu(Vect_k, k)` -/

structure Chu (k : Type) [Field k] : Type 1 where
  V : Type
  W : Type
  [instAddV : AddCommGroup V]
  [instModV : Module k V]
  [instAddW : AddCommGroup W]
  [instModW : Module k W]
  pairing : V →ₗ[k] W →ₗ[k] k

instance {k : Type} [Field k] (X : Chu k) : AddCommGroup X.V := X.instAddV
instance {k : Type} [Field k] (X : Chu k) : Module k X.V := X.instModV
instance {k : Type} [Field k] (X : Chu k) : AddCommGroup X.W := X.instAddW
instance {k : Type} [Field k] (X : Chu k) : Module k X.W := X.instModW

structure ChuHom {k : Type} [Field k] (X Y : Chu k) : Type where
  f : X.V →ₗ[k] Y.V
  g : Y.W →ₗ[k] X.W
  adj : ∀ (v : X.V) (w : Y.W), Y.pairing (f v) w = X.pairing v (g w)

lemma ChuHom.ext {k : Type} [Field k] {X Y : Chu k} {φ ψ : ChuHom X Y}
    (hf : φ.f = ψ.f) (hg : φ.g = ψ.g) : φ = ψ := by
  cases φ; cases ψ; congr

instance {k : Type} [Field k] : Category.{0, 1} (Chu k) where
  Hom X Y := ChuHom X Y
  id X := ⟨LinearMap.id, LinearMap.id, fun _ _ => rfl⟩
  comp φ ψ :=
    ⟨ψ.f.comp φ.f, φ.g.comp ψ.g, fun v w => by
      dsimp only [LinearMap.comp_apply]
      rw [ψ.adj (φ.f v) w, φ.adj v (ψ.g w)]⟩
  id_comp _ := ChuHom.ext (LinearMap.comp_id _) (LinearMap.id_comp _)
  comp_id _ := ChuHom.ext (LinearMap.id_comp _) (LinearMap.comp_id _)
  assoc _ _ _ := ChuHom.ext (LinearMap.comp_assoc _ _ _) (LinearMap.comp_assoc _ _ _).symm

instance {k : Type} [Field k] {X Y : Chu k} : AddCommGroup (X ⟶ Y) where
  add φ ψ :=
    ⟨φ.f + ψ.f, φ.g + ψ.g, fun v w => by
      simp only [LinearMap.add_apply, map_add, φ.adj, ψ.adj]⟩
  zero := ⟨0, 0, fun _ _ => by simp⟩
  neg φ := ⟨-φ.f, -φ.g, fun v w => by simp [φ.adj]⟩
  sub φ ψ := ⟨φ.f - ψ.f, φ.g - ψ.g, fun v w => by simp [φ.adj, ψ.adj]⟩
  nsmul n φ :=
    ⟨n • φ.f, n • φ.g, fun v w => by
      simp only [LinearMap.smul_apply, map_nsmul, φ.adj]⟩
  zsmul n φ :=
    ⟨n • φ.f, n • φ.g, fun v w => by
      simp only [LinearMap.smul_apply, map_zsmul, φ.adj]⟩
  add_assoc a b c := ChuHom.ext (add_assoc a.f b.f c.f) (add_assoc a.g b.g c.g)
  zero_add a := ChuHom.ext (zero_add a.f) (zero_add a.g)
  add_zero a := ChuHom.ext (add_zero a.f) (add_zero a.g)
  nsmul_zero a := ChuHom.ext (zero_nsmul a.f) (zero_nsmul a.g)
  nsmul_succ n a := ChuHom.ext (succ_nsmul a.f n) (succ_nsmul a.g n)
  zsmul_zero' a := ChuHom.ext (zero_zsmul a.f) (zero_zsmul a.g)
  zsmul_succ' n a := ChuHom.ext
    (by change ((n : ℤ) + 1) • a.f = (n : ℤ) • a.f + a.f; rw [add_zsmul, one_zsmul])
    (by change ((n : ℤ) + 1) • a.g = (n : ℤ) • a.g + a.g; rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := ChuHom.ext
    (by change (Int.negSucc n) • a.f = -(((n : ℤ) + 1) • a.f); rw [Int.negSucc_eq, neg_zsmul])
    (by change (Int.negSucc n) • a.g = -(((n : ℤ) + 1) • a.g); rw [Int.negSucc_eq, neg_zsmul])
  neg_add_cancel a := ChuHom.ext (neg_add_cancel a.f) (neg_add_cancel a.g)
  add_comm a b := ChuHom.ext (add_comm a.f b.f) (add_comm a.g b.g)
  sub_eq_add_neg a b := ChuHom.ext (sub_eq_add_neg a.f b.f) (sub_eq_add_neg a.g b.g)

@[simp] lemma chu_id_f {k : Type} [Field k] (X : Chu k) : (𝟙 X : X ⟶ X).f = LinearMap.id := rfl
@[simp] lemma chu_id_g {k : Type} [Field k] (X : Chu k) : (𝟙 X : X ⟶ X).g = LinearMap.id := rfl
@[simp] lemma chu_comp_f {k : Type} [Field k] {X Y Z : Chu k} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).f = ψ.f.comp φ.f := rfl
@[simp] lemma chu_comp_g {k : Type} [Field k] {X Y Z : Chu k} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).g = φ.g.comp ψ.g := rfl
@[simp] lemma chu_zero_f {k : Type} [Field k] {X Y : Chu k} : (0 : X ⟶ Y).f = 0 := rfl
@[simp] lemma chu_zero_g {k : Type} [Field k] {X Y : Chu k} : (0 : X ⟶ Y).g = 0 := rfl
@[simp] lemma chu_add_f {k : Type} [Field k] {X Y : Chu k} (φ ψ : X ⟶ Y) :
    (φ + ψ).f = φ.f + ψ.f := rfl
@[simp] lemma chu_add_g {k : Type} [Field k] {X Y : Chu k} (φ ψ : X ⟶ Y) :
    (φ + ψ).g = φ.g + ψ.g := rfl

instance {k : Type} [Field k] : Preadditive (Chu k) where
  add_comp _ _ _ f f' g := ChuHom.ext (LinearMap.comp_add _ _ _) (LinearMap.add_comp _ _ _)
  comp_add _ _ _ f g g' := ChuHom.ext (LinearMap.add_comp _ _ _) (LinearMap.comp_add _ _ _)

/-! ### Part 3: Abelian structure on `Chu k` -/

section AbelianChu

variable {k : Type} [Field k]

def piObj {n : ℕ} (F : Fin n → Chu k) : Chu k where
  V := ∀ j, (F j).V
  W := ∀ j, (F j).W
  pairing :=
    { toFun := fun v =>
        { toFun := fun w => ∑ j : Fin n, (F j).pairing (v j) (w j)
          map_add' := fun w₁ w₂ => by
            simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun r w => by
            simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro w
        change ∑ j : Fin n, (F j).pairing (v₁ j + v₂ j) (w j) =
          (∑ j : Fin n, (F j).pairing (v₁ j) (w j)) + ∑ j : Fin n, (F j).pairing (v₂ j) (w j)
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        apply LinearMap.ext; intro w
        change ∑ j : Fin n, (F j).pairing (r • v j) (w j) =
          r * ∑ j : Fin n, (F j).pairing (v j) (w j)
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum] }

def piProj {n : ℕ} (F : Fin n → Chu k) (j : Fin n) : piObj F ⟶ F j where
  f := LinearMap.proj j
  g := LinearMap.single k (fun i => (F i).W) j
  adj v w := by
    change (F j).pairing (v j) w =
      ∑ i : Fin n, (F i).pairing (v i) (Pi.single (M := fun t => (F t).W) j w i)
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

instance : HasFiniteProducts (Chu k) where
  out n := by
    refine ⟨fun F => ⟨⟨⟨?_, ?_⟩⟩⟩⟩
    · refine ⟨piObj (fun j => F.obj ⟨j⟩),
        Discrete.natTrans fun ⟨j⟩ => piProj (fun i => F.obj ⟨i⟩) j⟩
    · refine
        { lift := fun s =>
            let gs : ∀ j : Fin n, (F.obj ⟨j⟩).W →ₗ[k] s.pt.W := fun j => (s.π.app ⟨j⟩).g
            { f := LinearMap.pi (fun j => (s.π.app ⟨j⟩).f)
              g :=
                { toFun := fun (w : ∀ j : Fin n, (F.obj ⟨j⟩).W) => ∑ j : Fin n, gs j (w j)
                  map_add' := fun (w₁ w₂ : ∀ j : Fin n, (F.obj ⟨j⟩).W) => by
                    show ∑ j : Fin n, gs j (w₁ j + w₂ j) =
                      (∑ j : Fin n, gs j (w₁ j)) + ∑ j : Fin n, gs j (w₂ j)
                    simp_rw [map_add, Finset.sum_add_distrib]
                  map_smul' := fun r (w : ∀ j : Fin n, (F.obj ⟨j⟩).W) => by
                    show ∑ j : Fin n, gs j (r • w j) = r • ∑ j : Fin n, gs j (w j)
                    simp_rw [map_smul, Finset.smul_sum] }
              adj := fun v w => by
                change ∑ j : Fin n, (F.obj ⟨j⟩).pairing ((s.π.app ⟨j⟩).f v) (w j) =
                  s.pt.pairing v (∑ j : Fin n, gs j (w j))
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                exact (s.π.app ⟨j⟩).adj v (w j) }
          fac := fun s ⟨j⟩ => by
            apply ChuHom.ext
            · apply LinearMap.ext; intro x; rfl
            · apply LinearMap.ext; intro w
              change ∑ i : Fin n,
                (s.π.app ⟨i⟩).g (Pi.single (M := fun t => (F.obj ⟨t⟩).W) j w i) =
                  (s.π.app ⟨j⟩).g w
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Pi.single_eq_of_ne hij]
              · intro hj; exact absurd (Finset.mem_univ j) hj
          uniq := fun s m hm => by
            apply ChuHom.ext
            · apply LinearMap.ext; intro x; funext j
              exact congr_arg (fun t : s.pt ⟶ F.obj ⟨j⟩ => t.f x) (hm ⟨j⟩)
            · apply LinearMap.ext; intro (w : ∀ j : Fin n, (F.obj ⟨j⟩).W)
              let mg : (∀ j : Fin n, (F.obj ⟨j⟩).W) →ₗ[k] s.pt.W := m.g
              have hw : w = ∑ j : Fin n,
                  Pi.single (M := fun t => (F.obj ⟨t⟩).W) j (w j) := by
                funext i
                rw [Finset.sum_apply, Finset.sum_eq_single i]
                · simp
                · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
                · intro hi; exact absurd (Finset.mem_univ i) hi
              change mg w = ∑ j : Fin n, ((s.π.app ⟨j⟩).g (w j) : s.pt.W)
              conv_lhs => rw [hw]
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              exact congr_arg (fun t : s.pt ⟶ F.obj ⟨j⟩ => (t.g (w j) : s.pt.W)) (hm ⟨j⟩) }

def kerObj {X Y : Chu k} (φ : X ⟶ Y) : Chu k where
  V := LinearMap.ker φ.f
  W := X.W ⧸ LinearMap.range φ.g
  pairing :=
    { toFun := fun v =>
        Submodule.liftQ (LinearMap.range φ.g) (X.pairing v.1) (by
          rintro w ⟨w₂, rfl⟩
          rw [LinearMap.mem_ker, ← φ.adj v.1 w₂, v.2, map_zero, LinearMap.zero_apply])
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro q
        refine Quotient.inductionOn q fun w => ?_
        change X.pairing (v₁.1 + v₂.1) w = X.pairing v₁.1 w + X.pairing v₂.1 w
        simp [map_add]
      map_smul' := fun r v => by
        apply LinearMap.ext; intro q
        refine Quotient.inductionOn q fun w => ?_
        change X.pairing (r • v.1) w = r * X.pairing v.1 w
        simp [map_smul] }

def kerMap {X Y : Chu k} (φ : X ⟶ Y) : kerObj φ ⟶ X where
  f := Submodule.subtype (LinearMap.ker φ.f)
  g := Submodule.mkQ (LinearMap.range φ.g)
  adj _ _ := rfl

lemma kerMap_comp {X Y : Chu k} (φ : X ⟶ Y) : kerMap φ ≫ φ = 0 := by
  apply ChuHom.ext
  · apply LinearMap.ext; rintro ⟨v, hv⟩; exact hv
  · apply LinearMap.ext; intro w₂
    change Submodule.mkQ (LinearMap.range φ.g) (φ.g w₂) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨w₂, rfl⟩

def kerIsLimit {X Y : Chu k} (φ : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kerMap φ) (kerMap_comp φ)) :=
  KernelFork.IsLimit.ofι (kerMap φ) (kerMap_comp φ)
    (fun {T} ψ hψ =>
      { f := ψ.f.codRestrict (LinearMap.ker φ.f) fun t =>
          congr_arg (fun m : T ⟶ Y => m.f t) hψ
        g := Submodule.liftQ (LinearMap.range φ.g) ψ.g (by
          rintro w ⟨w₂, rfl⟩
          exact congr_arg (fun m : T ⟶ Y => m.g w₂) hψ)
        adj := fun t q => by
          refine Quotient.inductionOn q fun w => ?_
          exact ψ.adj t w })
    (fun {T} ψ _ => ChuHom.ext (by apply LinearMap.ext; intro t; rfl)
      (by apply LinearMap.ext; intro w; rfl))
    (fun {T} ψ _ m hm => by
      apply ChuHom.ext
      · apply LinearMap.ext; intro t
        apply Subtype.ext
        exact congr_arg (fun u : T ⟶ X => u.f t) hm
      · apply LinearMap.ext; intro q
        refine Quotient.inductionOn q fun w => ?_
        exact congr_arg (fun u : T ⟶ X => u.g w) hm)

instance : HasKernels (Chu k) where
  has_limit f := ⟨⟨⟨KernelFork.ofι (kerMap f) (kerMap_comp f), kerIsLimit f⟩⟩⟩

def cokerObj {X Y : Chu k} (φ : X ⟶ Y) : Chu k where
  V := Y.V ⧸ LinearMap.range φ.f
  W := LinearMap.ker φ.g
  pairing :=
    Submodule.liftQ (LinearMap.range φ.f)
      (LinearMap.compl₂ Y.pairing (Submodule.subtype (LinearMap.ker φ.g))) (by
        rintro v ⟨v₁, rfl⟩
        rw [LinearMap.mem_ker]
        apply LinearMap.ext; rintro ⟨w, hw⟩
        change Y.pairing (φ.f v₁) w = 0
        rw [φ.adj v₁ w, hw, map_zero])

def cokerMap {X Y : Chu k} (φ : X ⟶ Y) : Y ⟶ cokerObj φ where
  f := Submodule.mkQ (LinearMap.range φ.f)
  g := Submodule.subtype (LinearMap.ker φ.g)
  adj _ _ := rfl

lemma comp_cokerMap {X Y : Chu k} (φ : X ⟶ Y) : φ ≫ cokerMap φ = 0 := by
  apply ChuHom.ext
  · apply LinearMap.ext; intro v₁
    change Submodule.mkQ (LinearMap.range φ.f) (φ.f v₁) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v₁, rfl⟩
  · apply LinearMap.ext; rintro ⟨w, hw⟩; exact hw

def cokerIsColimit {X Y : Chu k} (φ : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (cokerMap φ) (comp_cokerMap φ)) :=
  CokernelCofork.IsColimit.ofπ (cokerMap φ) (comp_cokerMap φ)
    (fun {T} ψ hψ =>
      { f := Submodule.liftQ (LinearMap.range φ.f) ψ.f (by
          rintro v ⟨v₁, rfl⟩
          exact congr_arg (fun m : X ⟶ T => m.f v₁) hψ)
        g := ψ.g.codRestrict (LinearMap.ker φ.g) fun t =>
          congr_arg (fun m : X ⟶ T => m.g t) hψ
        adj := fun q t => by
          refine Quotient.inductionOn q fun y => ?_
          exact ψ.adj y t })
    (fun {T} ψ _ => ChuHom.ext (by apply LinearMap.ext; intro y; rfl)
      (by apply LinearMap.ext; intro t; rfl))
    (fun {T} ψ _ m hm => by
      apply ChuHom.ext
      · apply LinearMap.ext; intro q
        refine Quotient.inductionOn q fun y => ?_
        exact congr_arg (fun u : Y ⟶ T => u.f y) hm
      · apply LinearMap.ext; intro t
        apply Subtype.ext
        exact congr_arg (fun u : Y ⟶ T => u.g t) hm)

instance : HasCokernels (Chu k) where
  has_colimit f := ⟨⟨⟨CokernelCofork.ofπ (cokerMap f) (comp_cokerMap f), cokerIsColimit f⟩⟩⟩

lemma mono_f_inj_g_surj {X Y : Chu k} (φ : X ⟶ Y) [Mono φ] :
    Function.Injective φ.f ∧ Function.Surjective φ.g := by
  have hzero : kerMap φ = 0 := by
    rw [← cancel_mono φ, kerMap_comp, zero_comp]
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact congr_arg (fun m : kerObj φ ⟶ X => m.f ⟨v, hv⟩) hzero
  · intro w
    have hq : Submodule.mkQ (LinearMap.range φ.g) w = 0 :=
      congr_arg (fun m : kerObj φ ⟶ X => m.g w) hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hq

lemma epi_f_surj_g_inj {X Y : Chu k} (φ : X ⟶ Y) [Epi φ] :
    Function.Surjective φ.f ∧ Function.Injective φ.g := by
  have hzero : cokerMap φ = 0 := by
    rw [← cancel_epi φ, comp_cokerMap, comp_zero]
  constructor
  · intro v
    have hq : Submodule.mkQ (LinearMap.range φ.f) v = 0 :=
      congr_arg (fun m : Y ⟶ cokerObj φ => m.f v) hzero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hq
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    exact congr_arg (fun m : Y ⟶ cokerObj φ => m.g ⟨w, hw⟩) hzero

instance : IsNormalMonoCategory (Chu k) where
  normalMonoOfMono {X Y} φ _ := by
    obtain ⟨hfinj, hgsurj⟩ := mono_f_inj_g_surj φ
    let ef := LinearEquiv.ofInjective φ.f hfinj
    let eg := LinearMap.quotKerEquivOfSurjective φ.g hgsurj
    have hmem : ∀ {T : Chu k} (ψ : T ⟶ Y), ψ ≫ cokerMap φ = 0 →
        ∀ t, ψ.f t ∈ LinearMap.range φ.f := by
      intro T ψ hψ t
      have h : Submodule.mkQ (LinearMap.range φ.f) (ψ.f t) = 0 :=
        congr_arg (fun m : T ⟶ cokerObj φ => m.f t) hψ
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      exact h
    have hker : ∀ {T : Chu k} (ψ : T ⟶ Y), ψ ≫ cokerMap φ = 0 →
        LinearMap.ker φ.g ≤ LinearMap.ker ψ.g := by
      intro T ψ hψ w hw
      exact congr_arg (fun m : T ⟶ cokerObj φ => m.g ⟨w, hw⟩) hψ
    have heg : ∀ w₂ : Y.W, eg.symm (φ.g w₂) = Submodule.Quotient.mk w₂ := by
      intro w₂
      apply eg.injective
      simp [eg]
    refine ⟨NormalMono.mk (cokerObj φ) (cokerMap φ) (comp_cokerMap φ) ?_⟩
    refine KernelFork.IsLimit.ofι φ (comp_cokerMap φ)
      (fun {T} ψ hψ =>
        { f := ef.symm.toLinearMap.comp (ψ.f.codRestrict (LinearMap.range φ.f) (hmem ψ hψ))
          g := (Submodule.liftQ (LinearMap.ker φ.g) ψ.g (hker ψ hψ)).comp eg.symm.toLinearMap
          adj := fun t w₁ => by
            obtain ⟨w₂, rfl⟩ := hgsurj w₁
            dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
            rw [← φ.adj]
            have hf : φ.f (ef.symm ((ψ.f.codRestrict (LinearMap.range φ.f) (hmem ψ hψ)) t)) =
                ψ.f t :=
              congr_arg Subtype.val (ef.apply_symm_apply ⟨ψ.f t, hmem ψ hψ t⟩)
            rw [hf, ψ.adj, heg w₂, Submodule.liftQ_apply] })
      (fun {T} ψ hψ => by
        apply ChuHom.ext
        · apply LinearMap.ext; intro t
          dsimp only [chu_comp_f, LinearMap.comp_apply, LinearEquiv.coe_coe]
          exact congr_arg Subtype.val (ef.apply_symm_apply ⟨ψ.f t, hmem ψ hψ t⟩)
        · apply LinearMap.ext; intro w₂
          dsimp only [chu_comp_g, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [heg w₂, Submodule.liftQ_apply])
      (fun {T} ψ hψ m hm => by
        apply ChuHom.ext
        · apply LinearMap.ext; intro t
          apply hfinj
          have h1 : φ.f (m.f t) = ψ.f t := congr_arg (fun u : T ⟶ Y => u.f t) hm
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          have h2 : φ.f (ef.symm ((ψ.f.codRestrict (LinearMap.range φ.f) (hmem ψ hψ)) t)) =
              ψ.f t :=
            congr_arg Subtype.val (ef.apply_symm_apply ⟨ψ.f t, hmem ψ hψ t⟩)
          exact h1.trans h2.symm
        · apply LinearMap.ext; intro w₁
          obtain ⟨w₂, rfl⟩ := hgsurj w₁
          have h1 : m.g (φ.g w₂) = ψ.g w₂ := congr_arg (fun u : T ⟶ Y => u.g w₂) hm
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [heg w₂, Submodule.liftQ_apply]
          exact h1)

instance : IsNormalEpiCategory (Chu k) where
  normalEpiOfEpi {X Y} φ _ := by
    obtain ⟨hfsurj, hginj⟩ := epi_f_surj_g_inj φ
    let ef := LinearMap.quotKerEquivOfSurjective φ.f hfsurj
    let eg := LinearEquiv.ofInjective φ.g hginj
    have hker : ∀ {T : Chu k} (ψ : X ⟶ T), kerMap φ ≫ ψ = 0 →
        LinearMap.ker φ.f ≤ LinearMap.ker ψ.f := by
      intro T ψ hψ v hv
      exact congr_arg (fun m : kerObj φ ⟶ T => m.f ⟨v, hv⟩) hψ
    have hmem : ∀ {T : Chu k} (ψ : X ⟶ T), kerMap φ ≫ ψ = 0 →
        ∀ t, ψ.g t ∈ LinearMap.range φ.g := by
      intro T ψ hψ t
      have h : Submodule.mkQ (LinearMap.range φ.g) (ψ.g t) = 0 :=
        congr_arg (fun m : kerObj φ ⟶ T => m.g t) hψ
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      exact h
    have hef : ∀ v₁ : X.V, ef.symm (φ.f v₁) = Submodule.Quotient.mk v₁ := by
      intro v₁
      apply ef.injective
      simp [ef]
    refine ⟨NormalEpi.mk (kerObj φ) (kerMap φ) (kerMap_comp φ) ?_⟩
    refine CokernelCofork.IsColimit.ofπ φ (kerMap_comp φ)
      (fun {T} ψ hψ =>
        { f := (Submodule.liftQ (LinearMap.ker φ.f) ψ.f (hker ψ hψ)).comp ef.symm.toLinearMap
          g := eg.symm.toLinearMap.comp (ψ.g.codRestrict (LinearMap.range φ.g) (hmem ψ hψ))
          adj := fun v₂ t => by
            obtain ⟨v₁, rfl⟩ := hfsurj v₂
            dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
            rw [hef v₁, Submodule.liftQ_apply, ψ.adj, φ.adj]
            have hg : φ.g (eg.symm ((ψ.g.codRestrict (LinearMap.range φ.g) (hmem ψ hψ)) t)) =
                ψ.g t :=
              congr_arg Subtype.val (eg.apply_symm_apply ⟨ψ.g t, hmem ψ hψ t⟩)
            rw [hg] })
      (fun {T} ψ hψ => by
        apply ChuHom.ext
        · apply LinearMap.ext; intro v₁
          dsimp only [chu_comp_f, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [hef v₁, Submodule.liftQ_apply]
        · apply LinearMap.ext; intro t
          dsimp only [chu_comp_g, LinearMap.comp_apply, LinearEquiv.coe_coe]
          exact congr_arg Subtype.val (eg.apply_symm_apply ⟨ψ.g t, hmem ψ hψ t⟩))
      (fun {T} ψ hψ m hm => by
        apply ChuHom.ext
        · apply LinearMap.ext; intro v₂
          obtain ⟨v₁, rfl⟩ := hfsurj v₂
          have h1 : m.f (φ.f v₁) = ψ.f v₁ := congr_arg (fun u : X ⟶ T => u.f v₁) hm
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [hef v₁, Submodule.liftQ_apply]
          exact h1
        · apply LinearMap.ext; intro t
          apply hginj
          have h1 : φ.g (m.g t) = ψ.g t := congr_arg (fun u : X ⟶ T => u.g t) hm
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          have h2 : φ.g (eg.symm ((ψ.g.codRestrict (LinearMap.range φ.g) (hmem ψ hψ)) t)) =
              ψ.g t :=
            congr_arg Subtype.val (eg.apply_symm_apply ⟨ψ.g t, hmem ψ hψ t⟩)
          exact h1.trans h2.symm)

instance : Abelian (Chu k) := Abelian.mk

/-! ### Part 4: Self-duality and full, faithful, exact embeddings `iB` and `iC` -/

abbrev dualFunctor (k : Type) [Field k] : (Chu k)ᵒᵖ ⥤ Chu k where
  obj X := ⟨X.unop.W, X.unop.V, X.unop.pairing.flip⟩
  map φ := ⟨φ.unop.g, φ.unop.f, fun w v => (φ.unop.adj v w).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev dualInverse (k : Type) [Field k] : Chu k ⥤ (Chu k)ᵒᵖ where
  obj X := Opposite.op ⟨X.W, X.V, X.pairing.flip⟩
  map φ := Opposite.op ⟨φ.g, φ.f, fun w v => (φ.adj v w).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def dualEquiv (k : Type) [Field k] : (Chu k)ᵒᵖ ≌ Chu k where
  functor := dualFunctor k
  inverse := dualInverse k
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := ChuHom.ext rfl rfl

instance (k : Type) [Field k] : (dualFunctor k).IsEquivalence :=
  (dualEquiv k).isEquivalence_functor

abbrev iBFunctor (k : Type) [Field k] : ModuleCat.{0} k ⥤ Chu k where
  obj V := ⟨V, Module.Dual k V, Module.Dual.eval k V⟩
  map f := ⟨f.hom, f.hom.dualMap, fun _ _ => rfl⟩
  map_id _ := ChuHom.ext rfl rfl
  map_comp _ _ := ChuHom.ext rfl rfl

instance (k : Type) [Field k] : (iBFunctor k).Faithful where
  map_injective h := ModuleCat.hom_ext (congr_arg ChuHom.f h)

instance (k : Type) [Field k] : (iBFunctor k).Full where
  map_surjective {V₁ V₂} φ := by
    refine ⟨ModuleCat.ofHom φ.f, ?_⟩
    apply ChuHom.ext
    · rfl
    · apply LinearMap.ext; intro (ψ : Module.Dual k V₂)
      apply LinearMap.ext; intro (v : V₁)
      change ψ (φ.f v) = (φ.g ψ) v
      exact φ.adj v ψ

instance (k : Type) [Field k] : (iBFunctor k).Additive where
  map_add {X Y} f g := ChuHom.ext rfl (by
    apply LinearMap.ext; intro (ψ : Module.Dual k Y)
    apply LinearMap.ext; intro (v : X)
    change ψ (f.hom v + g.hom v) = ψ (f.hom v) + ψ (g.hom v)
    exact map_add ψ _ _)

instance (k : Type) [Field k] : PreservesLimitsOfShape WalkingParallelPair (iBFunctor k) where
  preservesLimit {F} := by
    let f₁ : F.obj .zero ⟶ F.obj .one := F.map WalkingParallelPairHom.left
    let f₂ : F.obj .zero ⟶ F.obj .one := F.map WalkingParallelPairHom.right
    let d : F.obj .zero →ₗ[k] F.obj .one := f₁.hom - f₂.hom
    let K : ModuleCat.{0} k := ModuleCat.of k (LinearMap.ker d)
    let ι : K ⟶ F.obj .zero := ModuleCat.ofHom (Submodule.subtype (LinearMap.ker d))
    have hι : ι ≫ f₁ = ι ≫ f₂ := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext; rintro ⟨v, hv⟩
      have hsub : f₁.hom v - f₂.hom v = 0 := hv
      exact sub_eq_zero.mp hsub
    let c : Cone F :=
      { pt := K
        π :=
          { app := fun j => match j with
              | .zero => ι
              | .one => ι ≫ f₁
            naturality := fun i j (g : WalkingParallelPairHom i j) => by
              cases g with
              | id _ => cases i <;> simp
              | left => simp [f₁]
              | right => simp [f₂, hι] } }
    let liftMod : ∀ s : Cone F, s.pt ⟶ K := fun s =>
      ModuleCat.ofHom ((s.π.app .zero).hom.codRestrict (LinearMap.ker d) fun x => by
        have h1 := s.w WalkingParallelPairHom.left
        have h2 := s.w WalkingParallelPairHom.right
        have heq : (s.π.app .zero ≫ f₁).hom x = (s.π.app .zero ≫ f₂).hom x := by
          rw [h1, h2]
        exact sub_eq_zero.mpr heq)
    have hc : IsLimit c :=
      { lift := liftMod
        fac := fun s j => by
          cases j with
          | zero => apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
          | one =>
            have h0 : liftMod s ≫ ι = s.π.app .zero := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
            change liftMod s ≫ (ι ≫ f₁) = s.π.app .one
            rw [← Category.assoc, h0]
            exact s.w WalkingParallelPairHom.left
        uniq := fun s m hm => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
          exact congr_arg (fun u : s.pt ⟶ F.obj .zero => u.hom x) (hm .zero) }
    refine preservesLimit_of_preserves_limit_cone hc ?_
    have hι_surj : Function.Surjective ι.hom.dualMap := by
      intro χ
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend χ
      exact ⟨ψ, hψ⟩
    have hι_ker : LinearMap.ker ι.hom.dualMap = LinearMap.range d.dualMap := by
      ext φ
      constructor
      · intro hφ
        have hφ0 : ι.hom.dualMap φ = 0 := LinearMap.mem_ker.mp hφ
        let e := d.quotKerEquivRange
        let φ₀ : LinearMap.range d →ₗ[k] k :=
          (Submodule.liftQ (LinearMap.ker d) φ (fun v hv => by
            rw [LinearMap.mem_ker]
            exact congr_arg (fun u : Module.Dual k (LinearMap.ker d) => u ⟨v, hv⟩) hφ0)).comp
            e.symm.toLinearMap
        obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ₀
        refine ⟨ψ, ?_⟩
        apply LinearMap.ext; intro v
        have h1 : ψ (d v) = φ₀ ⟨d v, ⟨v, rfl⟩⟩ :=
          congr_arg (fun u : LinearMap.range d →ₗ[k] k => u ⟨d v, ⟨v, rfl⟩⟩) hψ
        have h2 : e.symm ⟨d v, ⟨v, rfl⟩⟩ = Submodule.Quotient.mk v := by
          apply e.injective
          rw [e.apply_symm_apply]
          rfl
        change ψ (d v) = φ v
        rw [h1]
        dsimp only [φ₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [h2, Submodule.liftQ_apply]
      · rintro ⟨ψ, rfl⟩
        rw [LinearMap.mem_ker]
        apply LinearMap.ext; rintro ⟨v, hv⟩
        change ψ (d v) = 0
        rw [hv, map_zero]
    let ed := LinearMap.quotKerEquivOfSurjective ι.hom.dualMap hι_surj
    have hed : ∀ φ : Module.Dual k (F.obj .zero),
        ed.symm (ι.hom.dualMap φ) = Submodule.Quotient.mk φ := by
      intro φ; apply ed.injective; simp [ed]
    have hker_cone : ∀ (s : Cone (F ⋙ iBFunctor k)),
        LinearMap.ker ι.hom.dualMap ≤ LinearMap.ker (s.π.app .zero).g := by
      intro s
      rw [hι_ker]
      rintro _ ⟨ψ, rfl⟩
      have h1 : s.π.app .zero ≫ (iBFunctor k).map f₁ = s.π.app .one :=
        s.w WalkingParallelPairHom.left
      have h2 : s.π.app .zero ≫ (iBFunctor k).map f₂ = s.π.app .one :=
        s.w WalkingParallelPairHom.right
      have heq : (s.π.app .zero ≫ (iBFunctor k).map f₁).g ψ =
          (s.π.app .zero ≫ (iBFunctor k).map f₂).g ψ := by
        rw [h1, h2]
      have hdm : d.dualMap ψ = f₁.hom.dualMap ψ - f₂.hom.dualMap ψ := by
        apply LinearMap.ext; intro v
        change ψ (f₁.hom v - f₂.hom v) = ψ (f₁.hom v) - ψ (f₂.hom v)
        exact map_sub ψ _ _
      rw [LinearMap.mem_ker]
      change (s.π.app .zero).g (d.dualMap ψ) = 0
      rw [hdm, map_sub, sub_eq_zero]
      exact heq
    have hmem_cone : ∀ (s : Cone (F ⋙ iBFunctor k)) (x : s.pt.V),
        (s.π.app .zero).f x ∈ LinearMap.ker d := by
      intro s x
      have h1 : s.π.app .zero ≫ (iBFunctor k).map f₁ = s.π.app .one :=
        s.w WalkingParallelPairHom.left
      have h2 : s.π.app .zero ≫ (iBFunctor k).map f₂ = s.π.app .one :=
        s.w WalkingParallelPairHom.right
      have heq : (s.π.app .zero ≫ (iBFunctor k).map f₁).f x =
          (s.π.app .zero ≫ (iBFunctor k).map f₂).f x := by
        rw [h1, h2]
      exact sub_eq_zero.mpr heq
    let liftMap : ∀ s : Cone (F ⋙ iBFunctor k), s.pt ⟶ (iBFunctor k).obj K := fun s =>
      { f := (s.π.app .zero).f.codRestrict (LinearMap.ker d) (hmem_cone s)
        g := (Submodule.liftQ (LinearMap.ker ι.hom.dualMap) (s.π.app .zero).g (hker_cone s)).comp
          ed.symm.toLinearMap
        adj := fun x (χ : Module.Dual k K) => by
          obtain ⟨φ, rfl⟩ := hι_surj χ
          dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [hed φ, Submodule.liftQ_apply]
          exact (s.π.app .zero).adj x φ }
    have hfac0 : ∀ s : Cone (F ⋙ iBFunctor k), liftMap s ≫ (iBFunctor k).map ι = s.π.app .zero := by
      intro s
      apply ChuHom.ext
      · apply LinearMap.ext; intro x; rfl
      · apply LinearMap.ext; intro (φ : Module.Dual k (F.obj .zero))
        dsimp only [liftMap, chu_comp_g, LinearMap.comp_apply, LinearEquiv.coe_coe]
        change (Submodule.liftQ (LinearMap.ker ι.hom.dualMap) (s.π.app .zero).g (hker_cone s))
          (ed.symm (ι.hom.dualMap φ)) = (s.π.app .zero).g φ
        rw [hed φ, Submodule.liftQ_apply]
    refine
      { lift := liftMap
        fac := fun s j => by
          cases j with
          | zero => exact hfac0 s
          | one =>
            change liftMap s ≫ (iBFunctor k).map (ι ≫ f₁) = s.π.app .one
            rw [(iBFunctor k).map_comp, ← Category.assoc, hfac0 s]
            exact s.w WalkingParallelPairHom.left
        uniq := fun s m hm => by
          apply ChuHom.ext
          · apply LinearMap.ext; intro x; apply Subtype.ext
            exact congr_arg (fun u : s.pt ⟶ (iBFunctor k).obj (F.obj .zero) => u.f x) (hm .zero)
          · apply LinearMap.ext; intro (χ : Module.Dual k K)
            obtain ⟨φ, rfl⟩ := hι_surj χ
            have h1 : m.g (ι.hom.dualMap φ) = (s.π.app .zero).g φ :=
              congr_arg (fun u : s.pt ⟶ (iBFunctor k).obj (F.obj .zero) => u.g φ) (hm .zero)
            dsimp only [liftMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
            rw [hed φ, Submodule.liftQ_apply]
            exact h1 }

instance (k : Type) [Field k] : PreservesColimitsOfShape WalkingParallelPair (iBFunctor k) where
  preservesColimit {F} := by
    let f₁ : F.obj .zero ⟶ F.obj .one := F.map WalkingParallelPairHom.left
    let f₂ : F.obj .zero ⟶ F.obj .one := F.map WalkingParallelPairHom.right
    let d : F.obj .zero →ₗ[k] F.obj .one := f₁.hom - f₂.hom
    let Q : ModuleCat.{0} k := ModuleCat.of k (F.obj .one ⧸ LinearMap.range d)
    let q : F.obj .one ⟶ Q := ModuleCat.ofHom (Submodule.mkQ (LinearMap.range d))
    have hq : f₁ ≫ q = f₂ ≫ q := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro v
      change Submodule.mkQ (LinearMap.range d) (f₁.hom v) =
        Submodule.mkQ (LinearMap.range d) (f₂.hom v)
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨v, rfl⟩
    let c : Cocone F :=
      { pt := Q
        ι :=
          { app := fun j => match j with
              | .zero => f₁ ≫ q
              | .one => q
            naturality := fun i j (g : WalkingParallelPairHom i j) => by
              cases g with
              | id _ => cases i <;> simp
              | left => simp [f₁]
              | right => simp [f₂, hq] } }
    let descMod : ∀ s : Cocone F, Q ⟶ s.pt := fun s =>
      ModuleCat.ofHom (Submodule.liftQ (LinearMap.range d) (s.ι.app .one).hom (by
        rintro _ ⟨v, rfl⟩
        have h1 := s.w WalkingParallelPairHom.left
        have h2 := s.w WalkingParallelPairHom.right
        have heq : (f₁ ≫ s.ι.app .one).hom v = (f₂ ≫ s.ι.app .one).hom v := by
          rw [h1, h2]
        change (s.ι.app .one).hom (f₁.hom v - f₂.hom v) = 0
        rw [map_sub, sub_eq_zero]
        exact heq))
    have hc : IsColimit c :=
      { desc := descMod
        fac := fun s j => by
          cases j with
          | one => apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl
          | zero =>
            have h1 : q ≫ descMod s = s.ι.app .one := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; rfl
            change (f₁ ≫ q) ≫ descMod s = s.ι.app .zero
            rw [Category.assoc, h1]
            exact s.w WalkingParallelPairHom.left
        uniq := fun s m hm => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
          refine Quotient.inductionOn u fun y => ?_
          exact congr_arg (fun t : F.obj .one ⟶ s.pt => t.hom y) (hm .one) }
    refine preservesColimit_of_preserves_colimit_cocone hc ?_
    have hq_inj : Function.Injective q.hom.dualMap := by
      intro φ₁ φ₂ hφ
      apply LinearMap.ext; intro u
      refine Quotient.inductionOn u fun y => ?_
      exact congr_arg (fun t : Module.Dual k (F.obj .one) => t y) hφ
    have hker_f : ∀ s : Cocone (F ⋙ iBFunctor k),
        LinearMap.range d ≤ LinearMap.ker (s.ι.app .one).f := by
      rintro s _ ⟨v, rfl⟩
      have h1 : (iBFunctor k).map f₁ ≫ s.ι.app .one = s.ι.app .zero :=
        s.w WalkingParallelPairHom.left
      have h2 : (iBFunctor k).map f₂ ≫ s.ι.app .one = s.ι.app .zero :=
        s.w WalkingParallelPairHom.right
      have heq : ((iBFunctor k).map f₁ ≫ s.ι.app .one).f v =
          ((iBFunctor k).map f₂ ≫ s.ι.app .one).f v := by
        rw [h1, h2]
      rw [LinearMap.mem_ker]
      change (s.ι.app .one).f (f₁.hom v - f₂.hom v) = 0
      rw [map_sub, sub_eq_zero]
      exact heq
    let g1 : ∀ s : Cocone (F ⋙ iBFunctor k), s.pt.W →ₗ[k] Module.Dual k (F.obj .one) :=
      fun s => (s.ι.app .one).g
    have hker_g : ∀ (s : Cocone (F ⋙ iBFunctor k)) (t : s.pt.W),
        LinearMap.range d ≤ LinearMap.ker (g1 s t) := by
      rintro s t _ ⟨v, rfl⟩
      have h1 : (iBFunctor k).map f₁ ≫ s.ι.app .one = s.ι.app .zero :=
        s.w WalkingParallelPairHom.left
      have h2 : (iBFunctor k).map f₂ ≫ s.ι.app .one = s.ι.app .zero :=
        s.w WalkingParallelPairHom.right
      have heq : ((iBFunctor k).map f₁ ≫ s.ι.app .one).g t =
          ((iBFunctor k).map f₂ ≫ s.ι.app .one).g t := by
        rw [h1, h2]
      have heqv := congr_arg (fun φ : Module.Dual k (F.obj .zero) => φ v) heq
      rw [LinearMap.mem_ker]
      change g1 s t (f₁.hom v - f₂.hom v) = 0
      rw [map_sub, sub_eq_zero]
      exact heqv
    let descMap : ∀ s : Cocone (F ⋙ iBFunctor k), (iBFunctor k).obj Q ⟶ s.pt := fun s =>
      { f := Submodule.liftQ (LinearMap.range d) (s.ι.app .one).f (hker_f s)
        g :=
          { toFun := fun t =>
              Submodule.liftQ (LinearMap.range d) (g1 s t) (hker_g s t)
            map_add' := fun t₁ t₂ => by
              apply LinearMap.ext; intro u
              refine Quotient.inductionOn u fun y => ?_
              change g1 s (t₁ + t₂) y = g1 s t₁ y + g1 s t₂ y
              rw [map_add, LinearMap.add_apply]
            map_smul' := fun r t => by
              apply LinearMap.ext; intro u
              refine Quotient.inductionOn u fun y => ?_
              change g1 s (r • t) y = r * g1 s t y
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
        adj := fun (u : F.obj .one ⧸ LinearMap.range d) t => by
          refine Quotient.inductionOn u fun y => ?_
          exact (s.ι.app .one).adj y t }
    have hfac1 : ∀ s : Cocone (F ⋙ iBFunctor k),
        (iBFunctor k).map q ≫ descMap s = s.ι.app .one := by
      intro s
      apply ChuHom.ext
      · apply LinearMap.ext; intro y; rfl
      · apply LinearMap.ext; intro t
        apply LinearMap.ext; intro (y : F.obj .one); rfl
    refine
      { desc := descMap
        fac := fun s j => by
          cases j with
          | one => exact hfac1 s
          | zero =>
            change (iBFunctor k).map (f₁ ≫ q) ≫ descMap s = s.ι.app .zero
            rw [(iBFunctor k).map_comp, Category.assoc, hfac1 s]
            exact s.w WalkingParallelPairHom.left
        uniq := fun s m hm => by
          apply ChuHom.ext
          · apply LinearMap.ext; intro (u : F.obj .one ⧸ LinearMap.range d)
            refine Quotient.inductionOn u fun y => ?_
            exact congr_arg (fun t : (iBFunctor k).obj (F.obj .one) ⟶ s.pt => t.f y) (hm .one)
          · apply LinearMap.ext; intro t
            apply hq_inj
            exact congr_arg (fun u : (iBFunctor k).obj (F.obj .one) ⟶ s.pt => u.g t) (hm .one) }

instance (k : Type) [Field k] : PreservesFiniteLimits (iBFunctor k) :=
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts (iBFunctor k)

instance (k : Type) [Field k] : PreservesFiniteColimits (iBFunctor k) :=
  preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts (iBFunctor k)

abbrev iCFunctor (k : Type) [Field k] : (ModuleCat.{0} k)ᵒᵖ ⥤ Chu k :=
  (iBFunctor k).op ⋙ dualFunctor k

instance (k : Type) [Field k] : (iCFunctor k).Full := by
  dsimp only [iCFunctor]
  infer_instance

instance (k : Type) [Field k] : (iCFunctor k).Faithful := by
  dsimp only [iCFunctor]
  infer_instance

instance (k : Type) [Field k] : PreservesFiniteLimits (iBFunctor k).op where
  preservesFiniteLimits J _ _ :=
    ⟨fun {K} =>
      { preserves := fun {c} hc => by
          let cu : Cocone K.leftOp :=
            { pt := c.pt.unop
              ι :=
                { app := fun j => (c.π.app j.unop).unop
                  naturality := fun i j f => by
                    dsimp
                    rw [Category.comp_id]
                    exact congr_arg Quiver.Hom.unop (c.w f.unop) } }
          let toCone : Cocone K.leftOp → Cone K := fun s =>
            { pt := Opposite.op s.pt
              π :=
                { app := fun j => (s.ι.app (Opposite.op j)).op
                  naturality := fun i j f => by
                    have h := s.w f.op
                    simpa using (congr_arg Quiver.Hom.op h).symm } }
          have hcu : IsColimit cu :=
            { desc := fun s => (hc.lift (toCone s)).unop
              fac := fun s j => congr_arg Quiver.Hom.unop (hc.fac (toCone s) j.unop)
              uniq := fun s m hm =>
                congr_arg Quiver.Hom.unop (hc.uniq (toCone s) m.op
                  (fun j => congr_arg Quiver.Hom.op (hm (Opposite.op j)))) }
          have hFcu : IsColimit ((iBFunctor k).mapCocone cu) :=
            isColimitOfPreserves (iBFunctor k) hcu
          let toCocone : Cone (K ⋙ (iBFunctor k).op) → Cocone (K.leftOp ⋙ iBFunctor k) := fun s =>
            { pt := s.pt.unop
              ι :=
                { app := fun j => (s.π.app j.unop).unop
                  naturality := fun i j f => by
                    have h := s.w f.unop
                    simpa using (congr_arg Quiver.Hom.unop h) } }
          exact ⟨
            { lift := fun s => (hFcu.desc (toCocone s)).op
              fac := fun s j => congr_arg Quiver.Hom.op (hFcu.fac (toCocone s) (Opposite.op j))
              uniq := fun s m hm =>
                congr_arg Quiver.Hom.op (hFcu.uniq (toCocone s) m.unop
                  (fun j => congr_arg Quiver.Hom.unop (hm j.unop))) }⟩ }⟩

instance (k : Type) [Field k] : PreservesFiniteColimits (iBFunctor k).op where
  preservesFiniteColimits J _ _ :=
    ⟨fun {K} =>
      { preserves := fun {c} hc => by
          let cu : Cone K.leftOp :=
            { pt := c.pt.unop
              π :=
                { app := fun j => (c.ι.app j.unop).unop
                  naturality := fun i j f => by
                    dsimp
                    rw [Category.id_comp]
                    exact (congr_arg Quiver.Hom.unop (c.w f.unop)).symm } }
          let toCocone : Cone K.leftOp → Cocone K := fun s =>
            { pt := Opposite.op s.pt
              ι :=
                { app := fun j => (s.π.app (Opposite.op j)).op
                  naturality := fun i j f => by
                    have h := s.w f.op
                    simpa using (congr_arg Quiver.Hom.op h) } }
          have hcu : IsLimit cu :=
            { lift := fun s => (hc.desc (toCocone s)).unop
              fac := fun s j => congr_arg Quiver.Hom.unop (hc.fac (toCocone s) j.unop)
              uniq := fun s m hm =>
                congr_arg Quiver.Hom.unop (hc.uniq (toCocone s) m.op
                  (fun j => congr_arg Quiver.Hom.op (hm (Opposite.op j)))) }
          have hFcu : IsLimit ((iBFunctor k).mapCone cu) :=
            isLimitOfPreserves (iBFunctor k) hcu
          let toCone : Cocone (K ⋙ (iBFunctor k).op) → Cone (K.leftOp ⋙ iBFunctor k) := fun s =>
            { pt := s.pt.unop
              π :=
                { app := fun j => (s.ι.app j.unop).unop
                  naturality := fun i j f => by
                    have h := s.w f.unop
                    simpa using (congr_arg Quiver.Hom.unop h).symm } }
          exact ⟨
            { desc := fun s => (hFcu.lift (toCone s)).op
              fac := fun s j => congr_arg Quiver.Hom.op (hFcu.fac (toCone s) (Opposite.op j))
              uniq := fun s m hm =>
                congr_arg Quiver.Hom.op (hFcu.uniq (toCone s) m.unop
                  (fun j => congr_arg Quiver.Hom.unop (hm j.unop))) }⟩ }⟩

instance (k : Type) [Field k] : PreservesFiniteLimits (iCFunctor k) := by
  dsimp only [iCFunctor]
  infer_instance

instance (k : Type) [Field k] : PreservesFiniteColimits (iCFunctor k) := by
  dsimp only [iCFunctor]
  infer_instance

/-! ### Part 5: Exact intersection `B ∩ C = A` and duality on `A` -/

lemma finiteDimensional_of_surjective_eval {V : Type} [AddCommGroup V] [Module k V]
    (hsurj : Function.Surjective (Module.Dual.eval k V)) : FiniteDimensional k V := by
  by_contra hinf
  let b := Module.Basis.ofVectorSpace k V
  have hinfI : Infinite (Module.Basis.ofVectorSpaceIndex k V) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let : Fintype (Module.Basis.ofVectorSpaceIndex k V) := Fintype.ofFinite _
    exact hinf (Module.Finite.of_basis b)
  let one : Module.Dual k V := b.constr k (fun _ => (1 : k))
  let S : Submodule k (Module.Dual k V) := Submodule.span k (Set.range b.coord)
  have hone : one ∉ S := by
    intro hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    obtain ⟨j, hj⟩ := @Infinite.exists_notMem_finset _ hinfI c.support
    have hev := congr_arg (fun φ : Module.Dual k V => φ (b j)) hc
    have hlhs : (c.sum fun i a => a • b.coord i) (b j) = 0 := by
      rw [Finsupp.sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [Module.Basis.coord_apply, Module.Basis.repr_self]
      exact Or.inr (Finsupp.single_eq_of_ne hij)
    have hrhs : one (b j) = 1 := by
      simp [one]
    change (c.sum fun i a => a • b.coord i) (b j) = one (b j) at hev
    rw [hlhs, hrhs] at hev
    exact zero_ne_one hev
  let qone : Module.Dual k V ⧸ S := Submodule.mkQ S one
  have hq_ne : qone ≠ 0 := by
    intro h
    exact hone ((Submodule.Quotient.mk_eq_zero S).mp h)
  let eSpan : k ≃ₗ[k] ↥(Submodule.span k {qone}) :=
    LinearEquiv.toSpanNonzeroSingleton k (Module.Dual k V ⧸ S) qone hq_ne
  obtain ⟨L₂, hL₂⟩ := LinearMap.exists_extend eSpan.symm.toLinearMap
  let Φ : Module.Dual k (Module.Dual k V) := L₂.comp (Submodule.mkQ S)
  have hΦ_one : Φ one = 1 := by
    have hmem_span : qone ∈ Submodule.span k {qone} := Submodule.subset_span (Set.mem_singleton _)
    have h1 : L₂ qone = eSpan.symm ⟨qone, hmem_span⟩ :=
      congr_arg (fun u : ↥(Submodule.span k {qone}) →ₗ[k] k => u ⟨qone, hmem_span⟩) hL₂
    change L₂ qone = 1
    rw [h1]
    apply eSpan.injective
    rw [eSpan.apply_symm_apply]
    apply Subtype.ext
    simp [eSpan]
  have hΦ_coord : ∀ i, Φ (b.coord i) = 0 := by
    intro i
    change L₂ (Submodule.mkQ S (b.coord i)) = 0
    have hm : b.coord i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hm, map_zero]
  obtain ⟨v, hv⟩ := hsurj Φ
  have hv0 : v = 0 := by
    apply b.repr.injective
    ext i
    have h1 := congr_arg (fun ψ : Module.Dual k (Module.Dual k V) => ψ (b.coord i)) hv
    change b.coord i v = Φ (b.coord i) at h1
    rw [hΦ_coord i] at h1
    simpa [Module.Basis.coord_apply] using h1
  rw [hv0, map_zero] at hv
  have h01 : (0 : k) = 1 := by
    calc (0 : k) = (0 : Module.Dual k (Module.Dual k V)) one := rfl
      _ = Φ one := by rw [hv]
      _ = 1 := hΦ_one
  exact zero_ne_one h01

lemma iso_iB_iC_of_finiteDimensional (V : ModuleCat.{0} k) [FiniteDimensional k V] :
    Nonempty ((iBFunctor k).obj V ≅
      (iCFunctor k).obj (Opposite.op (ModuleCat.of k (Module.Dual k V)))) := by
  let e := Module.evalEquiv k V
  refine ⟨⟨⟨e.toLinearMap, LinearMap.id, fun _ _ => rfl⟩,
    ⟨e.symm.toLinearMap, LinearMap.id,
      fun (ψ : Module.Dual k (Module.Dual k V)) (φ : Module.Dual k V) => by
        change φ (e.symm ψ) = ψ φ
        exact congr_arg (fun u : Module.Dual k (Module.Dual k V) => u φ) (e.apply_symm_apply ψ)⟩,
    ChuHom.ext (by apply LinearMap.ext; intro v; exact e.symm_apply_apply v) rfl,
    ChuHom.ext (by apply LinearMap.ext; intro ψ; exact e.apply_symm_apply ψ) rfl⟩⟩

lemma iso_dual_iB_of_finiteDimensional (V : ModuleCat.{0} k) [FiniteDimensional k V] :
    Nonempty ((dualFunctor k).obj (Opposite.op ((iBFunctor k).obj V)) ≅
      (iBFunctor k).obj (ModuleCat.of k (Module.Dual k V))) := by
  let e := Module.evalEquiv k V
  refine ⟨⟨⟨LinearMap.id, e.symm.toLinearMap,
      fun (φ : Module.Dual k V) (ψ : Module.Dual k (Module.Dual k V)) => by
        change ψ φ = φ (e.symm ψ)
        exact (congr_arg (fun u : Module.Dual k (Module.Dual k V) => u φ)
          (e.apply_symm_apply ψ)).symm⟩,
    ⟨LinearMap.id, e.toLinearMap, fun _ _ => rfl⟩,
    ChuHom.ext rfl (by apply LinearMap.ext; intro v; exact e.symm_apply_apply v),
    ChuHom.ext rfl (by apply LinearMap.ext; intro ψ; exact e.apply_symm_apply ψ)⟩⟩

lemma finiteDimensional_of_iso_iB_iC (V : ModuleCat.{0} k) (W : (ModuleCat.{0} k)ᵒᵖ)
    (α : (iBFunctor k).obj V ≅ (iCFunctor k).obj W) : FiniteDimensional k V := by
  apply finiteDimensional_of_surjective_eval (k := k)
  intro Φ
  let fhom : V →ₗ[k] Module.Dual k W.unop := α.hom.f
  let ghom : W.unop →ₗ[k] Module.Dual k V := α.hom.g
  let finv : Module.Dual k W.unop →ₗ[k] V := α.inv.f
  let ginv : Module.Dual k V →ₗ[k] W.unop := α.inv.g
  let ψ : Module.Dual k W.unop := Φ.comp ghom
  refine ⟨finv ψ, ?_⟩
  apply LinearMap.ext; intro φ
  let w : W.unop := ginv φ
  have hgw : ghom w = φ :=
    congr_arg (fun m : (iBFunctor k).obj V ⟶ (iBFunctor k).obj V => m.g φ) α.hom_inv_id
  have hff : fhom (finv ψ) = ψ :=
    congr_arg (fun m : (iCFunctor k).obj W ⟶ (iCFunctor k).obj W => m.f ψ) α.inv_hom_id
  change φ (finv ψ) = Φ φ
  rw [← hgw]
  have hadj : fhom (finv ψ) w = ghom w (finv ψ) := α.hom.adj (finv ψ) w
  rw [← hadj, hff]
  rfl

end AbelianChu

end OMA.P_mo_486689

open CategoryTheory CategoryTheory.Limits OMA.P_mo_486689 in
theorem OMA.solution : type_of% @OMA.S_mo_486689.main := by
  intro k _
  refine ⟨Chu k, inferInstance, inferInstance, dualEquiv k, iBFunctor k, iCFunctor k,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ?_, ?_⟩
  · intro V
    constructor
    · intro hfd
      exact ⟨Opposite.op (ModuleCat.of k (Module.Dual k V)), iso_iB_iC_of_finiteDimensional V⟩
    · rintro ⟨W, ⟨α⟩⟩
      exact finiteDimensional_of_iso_iB_iC V W α
  · intro V _
    exact iso_dual_iB_of_finiteDimensional V
