import OMAStatements.S_mo_298654

namespace OMA.P_mo_298654

open OMA.S_mo_298654

/-! ### 1. Basic Linear-Algebra and Čech-Differential Lemmas -/

private lemma kLin_map_zero {K : Type*} [Field K] {V W : KSpace K} (f : KLin V W) :
    f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

private lemma kLin_map_neg {K : Type*} [Field K] {V W : KSpace K} (f : KLin V W)
    (x : V.carrier) : f.toFun (-x) = -f.toFun x := by
  have h := f.map_add (-x) x
  rw [neg_add_cancel, kLin_map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma kLin_map_sub {K : Type*} [Field K] {V W : KSpace K} (f : KLin V W)
    (x y : V.carrier) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  have h := f.map_add (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma kSpace_zero_smul {K : Type*} [Field K] (V : KSpace K) (x : V.carrier) :
    V.smul 0 x = 0 := by
  have h := V.add_smul 0 0 x
  rw [add_zero] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

private lemma kSpace_smul_zero {K : Type*} [Field K] (V : KSpace K) (a : K) :
    V.smul a 0 = 0 := by
  have h := V.smul_add a 0 0
  rw [add_zero] at h
  exact add_left_cancel (by rw [add_zero]; exact h.symm)

private lemma kSpace_smul_sub {K : Type*} [Field K] (V : KSpace K) (a : K)
    (x y : V.carrier) : V.smul a (x - y) = V.smul a x - V.smul a y := by
  have h := V.smul_add a (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma kSpace_sub_smul {K : Type*} [Field K] (V : KSpace K) (a b : K)
    (x : V.carrier) : V.smul (a - b) x = V.smul a x - V.smul b x := by
  have h := V.add_smul (a - b) b x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma ab_cancel3 {G : Type*} [AddCommGroup G] (a b c : G) :
    (a - b) - (a - c) + (b - c) = 0 := by
  rw [sub_sub_sub_cancel_left, ← neg_sub b c, neg_add_cancel]

private lemma cechD1_cechD0 {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I)
    (s : CechC0 F) (i j k : I) : cechD1 F (cechD0 F s) i j k = 0 := by
  unfold cechD1 cechD0
  rw [kLin_map_sub, kLin_map_sub, kLin_map_sub,
    ← F.compat_2 i j k (s k), ← F.compat_1 i j k (s j), ← F.compat_0 i j k (s i)]
  exact ab_cancel3 _ _ _

private lemma cechD0_map {K : Type*} [Field K] {I : Type*} {A B : CoverPresheaf K I}
    (φ : CoverMap A B) (s : CechC0 A) (i j : I) :
    (φ.f2 i j).toFun (cechD0 A s i j) = cechD0 B (fun t => (φ.f1 t).toFun (s t)) i j := by
  unfold cechD0
  rw [kLin_map_sub, φ.comm_r2R, φ.comm_r2L]

private lemma cechD1_map {K : Type*} [Field K] {I : Type*} {A B : CoverPresheaf K I}
    (φ : CoverMap A B) (c : CechC1 A) (i j k : I) :
    (φ.f3 i j k).toFun (cechD1 A c i j k) =
      cechD1 B (fun u v => (φ.f2 u v).toFun (c u v)) i j k := by
  unfold cechD1
  rw [(φ.f3 i j k).map_add, kLin_map_sub, φ.comm_r3_12, φ.comm_r3_02, φ.comm_r3_01]

private lemma cechD0_add {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I)
    (s t : CechC0 F) (i j : I) :
    cechD0 F (fun u => s u + t u) i j = cechD0 F s i j + cechD0 F t i j := by
  unfold cechD0
  rw [(F.r2R i j).map_add, (F.r2L i j).map_add, add_sub_add_comm]

private lemma cechD0_sub {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I)
    (s t : CechC0 F) (i j : I) :
    cechD0 F (fun u => s u - t u) i j = cechD0 F s i j - cechD0 F t i j := by
  unfold cechD0
  rw [kLin_map_sub, kLin_map_sub, sub_sub_sub_comm]

private lemma cechD0_smul {K : Type*} [Field K] {I : Type*} (F : CoverPresheaf K I)
    (a : K) (s : CechC0 F) (i j : I) :
    cechD0 F (fun u => (F.sec1 u).smul a (s u)) i j = (F.sec2 i j).smul a (cechD0 F s i j) := by
  unfold cechD0
  rw [(F.r2R i j).map_smul, (F.r2L i j).map_smul, kSpace_smul_sub]

/-! ### 2. Part 1: Explicit Čech Connecting Homomorphism and 6-Term Exactness -/

private lemma exists_cocycle_of_lift {K : Type*} [Field K] {I : Type*}
    {A B C : CoverPresheaf K I} {ι : CoverMap A B} {π : CoverMap B C}
    (hse : ShortExactCover ι π) (c : (CechH0 C).carrier)
    (σ : CechC0 B) (hσ : ∀ i, (π.f1 i).toFun (σ i) = c.1 i) :
    ∃ α : CechZ1 A, ∀ i j, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j := by
  have hex : ∀ i j, ∃ x : (A.sec2 i j).carrier, (ι.f2 i j).toFun x = cechD0 B σ i j := by
    intro i j
    apply (hse.exact2 i j (cechD0 B σ i j)).1
    rw [cechD0_map]
    have hfun : (fun t => (π.f1 t).toFun (σ t)) = c.1 := funext hσ
    rw [hfun]
    exact c.2 i j
  let αc : CechC1 A := fun i j => Classical.choose (hex i j)
  have hαc : ∀ i j, (ι.f2 i j).toFun (αc i j) = cechD0 B σ i j :=
    fun i j => Classical.choose_spec (hex i j)
  have hd1 : ∀ i j k, cechD1 A αc i j k = 0 := by
    intro i j k
    apply hse.inj3 i j k
    rw [cechD1_map, kLin_map_zero]
    have hfun : (fun u v => (ι.f2 u v).toFun (αc u v)) = cechD0 B σ :=
      funext fun u => funext fun v => hαc u v
    rw [hfun]
    exact cechD1_cechD0 B σ i j k
  exact ⟨⟨αc, hd1⟩, hαc⟩

private lemma cocycle_cohomologous_of_lifts {K : Type*} [Field K] {I : Type*}
    {A B C : CoverPresheaf K I} {ι : CoverMap A B} {π : CoverMap B C}
    (hse : ShortExactCover ι π) (c : (CechH0 C).carrier)
    (σ₁ σ₂ : CechC0 B)
    (hσ₁ : ∀ i, (π.f1 i).toFun (σ₁ i) = c.1 i)
    (hσ₂ : ∀ i, (π.f1 i).toFun (σ₂ i) = c.1 i)
    (α₁ α₂ : CechZ1 A)
    (hα₁ : ∀ i j, (ι.f2 i j).toFun (α₁.1 i j) = cechD0 B σ₁ i j)
    (hα₂ : ∀ i j, (ι.f2 i j).toFun (α₂.1 i j) = cechD0 B σ₂ i j) :
    Quotient.mk (cechSetoid A) α₁ = Quotient.mk (cechSetoid A) α₂ := by
  have hex : ∀ i, ∃ t : (A.sec1 i).carrier, (ι.f1 i).toFun t = σ₁ i - σ₂ i := by
    intro i
    apply (hse.exact1 i (σ₁ i - σ₂ i)).1
    rw [kLin_map_sub, hσ₁ i, hσ₂ i, sub_self]
  let t : CechC0 A := fun i => Classical.choose (hex i)
  have ht : ∀ i, (ι.f1 i).toFun (t i) = σ₁ i - σ₂ i :=
    fun i => Classical.choose_spec (hex i)
  apply Quotient.sound
  refine ⟨t, fun i j => ?_⟩
  apply hse.inj2 i j
  rw [kLin_map_sub, hα₁ i j, hα₂ i j, cechD0_map]
  have hfun : (fun u => (ι.f1 u).toFun (t u)) = (fun u => σ₁ u - σ₂ u) := funext ht
  rw [hfun, cechD0_sub]

private lemma part1_cech_exact (K : Type*) [Field K] (I : Type*)
    (A B C : CoverPresheaf K I) (ι : CoverMap A B) (π : CoverMap B C)
    (hse : ShortExactCover ι π) :
    ∃ δ : KLin (CechH0 C) (CechH1 A),
      IsCechConnecting ι π δ ∧
      (∀ δ' : KLin (CechH0 C) (CechH1 A), IsCechConnecting ι π δ' →
        ∀ c, δ'.toFun c = δ.toFun c) ∧
      Function.Injective (cechH0Map ι).toFun ∧
      (∀ b, (cechH0Map π).toFun b = 0 ↔ ∃ a, (cechH0Map ι).toFun a = b) ∧
      (∀ c, δ.toFun c = 0 ↔ ∃ b, (cechH0Map π).toFun b = c) ∧
      (∀ a, (cechH1Map ι).toFun a = 0 ↔ ∃ c, δ.toFun c = a) ∧
      (∀ b, (cechH1Map π).toFun b = 0 ↔ ∃ a, (cechH1Map ι).toFun a = b) := by
  let chooseLift : (CechH0 C).carrier → CechC0 B :=
    fun c i => Classical.choose (hse.surj1 i (c.1 i))
  have hchooseLift : ∀ c i, (π.f1 i).toFun (chooseLift c i) = c.1 i :=
    fun c i => Classical.choose_spec (hse.surj1 i (c.1 i))
  let chooseCocycle : (CechH0 C).carrier → CechZ1 A :=
    fun c => Classical.choose (exists_cocycle_of_lift hse c (chooseLift c) (hchooseLift c))
  have hchooseCocycle : ∀ c i j,
      (ι.f2 i j).toFun ((chooseCocycle c).1 i j) = cechD0 B (chooseLift c) i j :=
    fun c => Classical.choose_spec (exists_cocycle_of_lift hse c (chooseLift c) (hchooseLift c))
  have hδ_spec : ∀ (c : (CechH0 C).carrier) (σ : CechC0 B),
      (∀ i, (π.f1 i).toFun (σ i) = c.1 i) →
      ∃ α : CechZ1 A,
        (∀ i j, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j) ∧
        Quotient.mk (cechSetoid A) (chooseCocycle c) = Quotient.mk (cechSetoid A) α := by
    intro c σ hσ
    rcases exists_cocycle_of_lift hse c σ hσ with ⟨α, hα⟩
    exact ⟨α, hα, cocycle_cohomologous_of_lifts hse c (chooseLift c) σ (hchooseLift c) hσ
      (chooseCocycle c) α (hchooseCocycle c) hα⟩
  let δ : KLin (CechH0 C) (CechH1 A) :=
    { toFun := fun c => Quotient.mk (cechSetoid A) (chooseCocycle c)
      map_add := fun c₁ c₂ => by
        let σsum : CechC0 B := fun i => chooseLift c₁ i + chooseLift c₂ i
        have hσsum : ∀ i, (π.f1 i).toFun (σsum i) = (c₁ + c₂).1 i := fun i => by
          change (π.f1 i).toFun (chooseLift c₁ i + chooseLift c₂ i) = c₁.1 i + c₂.1 i
          rw [(π.f1 i).map_add, hchooseLift c₁ i, hchooseLift c₂ i]
        let αsum : CechZ1 A :=
          ⟨fun i j => (chooseCocycle c₁).1 i j + (chooseCocycle c₂).1 i j, fun i j k => by
            unfold cechD1
            rw [(A.r3_12 i j k).map_add, (A.r3_02 i j k).map_add, (A.r3_01 i j k).map_add,
              add_sub_add_comm, add_add_add_comm]
            have h1 := (chooseCocycle c₁).2 i j k
            have h2 := (chooseCocycle c₂).2 i j k
            unfold cechD1 at h1 h2
            rw [h1, h2, add_zero]⟩
        have hαsum : ∀ i j, (ι.f2 i j).toFun (αsum.1 i j) = cechD0 B σsum i j := fun i j => by
          change (ι.f2 i j).toFun ((chooseCocycle c₁).1 i j + (chooseCocycle c₂).1 i j) =
            cechD0 B (fun u => chooseLift c₁ u + chooseLift c₂ u) i j
          rw [(ι.f2 i j).map_add, hchooseCocycle c₁ i j, hchooseCocycle c₂ i j, cechD0_add]
        exact cocycle_cohomologous_of_lifts hse (c₁ + c₂) (chooseLift (c₁ + c₂)) σsum
          (hchooseLift (c₁ + c₂)) hσsum (chooseCocycle (c₁ + c₂)) αsum
          (hchooseCocycle (c₁ + c₂)) hαsum
      map_smul := fun a c => by
        let σsmul : CechC0 B := fun i => (B.sec1 i).smul a (chooseLift c i)
        have hσsmul : ∀ i, (π.f1 i).toFun (σsmul i) = ((CechH0 C).smul a c).1 i := fun i => by
          change (π.f1 i).toFun ((B.sec1 i).smul a (chooseLift c i)) = (C.sec1 i).smul a (c.1 i)
          rw [(π.f1 i).map_smul, hchooseLift c i]
        let αsmul : CechZ1 A :=
          ⟨fun i j => (A.sec2 i j).smul a ((chooseCocycle c).1 i j), fun i j k => by
            unfold cechD1
            rw [(A.r3_12 i j k).map_smul, (A.r3_02 i j k).map_smul, (A.r3_01 i j k).map_smul,
              ← kSpace_smul_sub, ← (A.sec3 i j k).smul_add]
            have h1 := (chooseCocycle c).2 i j k
            unfold cechD1 at h1
            rw [h1, kSpace_smul_zero]⟩
        have hαsmul : ∀ i j, (ι.f2 i j).toFun (αsmul.1 i j) = cechD0 B σsmul i j := fun i j => by
          change (ι.f2 i j).toFun ((A.sec2 i j).smul a ((chooseCocycle c).1 i j)) =
            cechD0 B (fun u => (B.sec1 u).smul a (chooseLift c u)) i j
          rw [(ι.f2 i j).map_smul, hchooseCocycle c i j, cechD0_smul]
        exact cocycle_cohomologous_of_lifts hse ((CechH0 C).smul a c)
          (chooseLift ((CechH0 C).smul a c)) σsmul
          (hchooseLift ((CechH0 C).smul a c)) hσsmul
          (chooseCocycle ((CechH0 C).smul a c)) αsmul
          (hchooseCocycle ((CechH0 C).smul a c)) hαsmul }
  refine ⟨δ, hδ_spec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Uniqueness of δ
    intro δ' hδ' c
    rcases hδ' c (chooseLift c) (hchooseLift c) with ⟨α', hα', hδ'eq⟩
    rw [hδ'eq]
    exact cocycle_cohomologous_of_lifts hse c (chooseLift c) (chooseLift c)
      (hchooseLift c) (hchooseLift c) α' (chooseCocycle c) hα' (hchooseCocycle c)
  · -- Injectivity of H^0(ι)
    intro a₁ a₂ ha
    apply Subtype.ext
    funext i
    apply hse.inj1 i
    exact congrFun (congrArg Subtype.val ha) i
  · -- Exactness at H^0(B)
    intro b
    constructor
    · intro hb
      have hex : ∀ i, ∃ x : (A.sec1 i).carrier, (ι.f1 i).toFun x = b.1 i := fun i =>
        (hse.exact1 i (b.1 i)).1 (congrFun (congrArg Subtype.val hb) i)
      let a : CechC0 A := fun i => Classical.choose (hex i)
      have ha : ∀ i, (ι.f1 i).toFun (a i) = b.1 i := fun i => Classical.choose_spec (hex i)
      have hd0 : ∀ i j, cechD0 A a i j = 0 := fun i j => by
        apply hse.inj2 i j
        rw [cechD0_map, kLin_map_zero]
        have hfun : (fun u => (ι.f1 u).toFun (a u)) = b.1 := funext ha
        rw [hfun]
        exact b.2 i j
      exact ⟨⟨a, hd0⟩, Subtype.ext (funext ha)⟩
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      funext i
      exact (hse.exact1 i ((ι.f1 i).toFun (a.1 i))).2 ⟨a.1 i, rfl⟩
  · -- Exactness at H^0(C)
    intro c
    constructor
    · intro hc
      have hrel : cechSetoid A (chooseCocycle c) ⟨fun _ _ => 0, fun i j k => by
          unfold cechD1; rw [kLin_map_zero, kLin_map_zero, kLin_map_zero, sub_zero, add_zero]⟩ :=
        Quotient.exact hc
      rcases hrel with ⟨t, ht⟩
      let b0 : CechC0 B := fun i => chooseLift c i - (ι.f1 i).toFun (t i)
      have hbd0 : ∀ i j, cechD0 B b0 i j = 0 := fun i j => by
        change cechD0 B (fun u => chooseLift c u - (ι.f1 u).toFun (t u)) i j = 0
        rw [cechD0_sub B (chooseLift c) (fun u => (ι.f1 u).toFun (t u)) i j, ← cechD0_map, ← hchooseCocycle c i j]
        have hti := ht i j
        dsimp only at hti
        rw [sub_zero] at hti
        rw [← hti, sub_self]
      refine ⟨⟨b0, hbd0⟩, Subtype.ext (funext fun i => ?_)⟩
      change (π.f1 i).toFun (chooseLift c i - (ι.f1 i).toFun (t i)) = c.1 i
      rw [kLin_map_sub, hchooseLift c i,
        (hse.exact1 i ((ι.f1 i).toFun (t i))).2 ⟨t i, rfl⟩, sub_zero]
    · rintro ⟨b, rfl⟩
      rcases hδ_spec ((cechH0Map π).toFun b) b.1 (fun _ => rfl) with ⟨α, hα, hδeq⟩
      rw [show δ.toFun ((cechH0Map π).toFun b) = Quotient.mk (cechSetoid A) (chooseCocycle _) from rfl,
        hδeq]
      apply Quotient.sound
      refine ⟨fun _ => 0, fun i j => ?_⟩
      have hα0 : α.1 i j = 0 := by
        apply hse.inj2 i j
        rw [hα i j, b.2 i j, kLin_map_zero]
      change α.1 i j - 0 = cechD0 A (fun _ => 0) i j
      unfold cechD0
      rw [hα0, sub_zero, kLin_map_zero, kLin_map_zero, sub_zero]
  · -- Exactness at H^1(A)
    intro a
    induction a using Quotient.ind with | _ α =>
    constructor
    · intro hιa
      have hrel : cechSetoid B
          ⟨fun i j => (ι.f2 i j).toFun (α.1 i j), fun i j k => by
            rw [← cechD1_map, α.2 i j k, kLin_map_zero]⟩
          ⟨fun _ _ => 0, fun i j k => by
            unfold cechD1; rw [kLin_map_zero, kLin_map_zero, kLin_map_zero, sub_zero, add_zero]⟩ :=
        Quotient.exact hιa
      rcases hrel with ⟨σ, hσ⟩
      have hσ' : ∀ i j, (ι.f2 i j).toFun (α.1 i j) = cechD0 B σ i j := fun i j => by
        have h := hσ i j
        dsimp only at h
        rw [sub_zero] at h
        exact h
      let c0 : CechC0 C := fun i => (π.f1 i).toFun (σ i)
      have hc0 : ∀ i j, cechD0 C c0 i j = 0 := fun i j => by
        rw [← cechD0_map, ← hσ' i j]
        exact (hse.exact2 i j ((ι.f2 i j).toFun (α.1 i j))).2 ⟨α.1 i j, rfl⟩
      refine ⟨⟨c0, hc0⟩, ?_⟩
      exact cocycle_cohomologous_of_lifts hse ⟨c0, hc0⟩ (chooseLift ⟨c0, hc0⟩) σ
        (hchooseLift ⟨c0, hc0⟩) (fun _ => rfl) (chooseCocycle ⟨c0, hc0⟩) α
        (hchooseCocycle ⟨c0, hc0⟩) hσ'
    · rintro ⟨c, hc⟩
      rw [← hc]
      apply Quotient.sound
      refine ⟨chooseLift c, fun i j => ?_⟩
      change (ι.f2 i j).toFun ((chooseCocycle c).1 i j) - 0 = cechD0 B (chooseLift c) i j
      rw [sub_zero, hchooseCocycle c i j]
  · -- Exactness at H^1(B)
    intro b
    induction b using Quotient.ind with | _ β =>
    constructor
    · intro hπb
      have hrel : cechSetoid C
          ⟨fun i j => (π.f2 i j).toFun (β.1 i j), fun i j k => by
            rw [← cechD1_map, β.2 i j k, kLin_map_zero]⟩
          ⟨fun _ _ => 0, fun i j k => by
            unfold cechD1; rw [kLin_map_zero, kLin_map_zero, kLin_map_zero, sub_zero, add_zero]⟩ :=
        Quotient.exact hπb
      rcases hrel with ⟨c, hc⟩
      let σ : CechC0 B := fun i => Classical.choose (hse.surj1 i (c i))
      have hσ : ∀ i, (π.f1 i).toFun (σ i) = c i := fun i => Classical.choose_spec (hse.surj1 i (c i))
      have hex : ∀ i j, ∃ a : (A.sec2 i j).carrier,
          (ι.f2 i j).toFun a = β.1 i j - cechD0 B σ i j := fun i j => by
        apply (hse.exact2 i j (β.1 i j - cechD0 B σ i j)).1
        rw [kLin_map_sub, cechD0_map]
        have hfun : (fun u => (π.f1 u).toFun (σ u)) = c := funext hσ
        rw [hfun]
        have h := hc i j
        dsimp only at h
        rw [sub_zero] at h
        rw [h, sub_self]
      let αc : CechC1 A := fun i j => Classical.choose (hex i j)
      have hαc : ∀ i j, (ι.f2 i j).toFun (αc i j) = β.1 i j - cechD0 B σ i j :=
        fun i j => Classical.choose_spec (hex i j)
      have hd1 : ∀ i j k, cechD1 A αc i j k = 0 := fun i j k => by
        apply hse.inj3 i j k
        rw [cechD1_map, kLin_map_zero]
        have hfun : (fun u v => (ι.f2 u v).toFun (αc u v)) =
            (fun u v => β.1 u v - cechD0 B σ u v) := funext fun u => funext fun v => hαc u v
        rw [hfun]
        unfold cechD1
        rw [kLin_map_sub, kLin_map_sub, kLin_map_sub, sub_sub_sub_comm, ← add_sub_add_comm]
        have hβ := β.2 i j k
        have hσ0 := cechD1_cechD0 B σ i j k
        unfold cechD1 at hβ hσ0
        rw [hβ, hσ0, sub_zero]
      refine ⟨Quotient.mk (cechSetoid A) ⟨αc, hd1⟩, ?_⟩
      apply Quotient.sound
      refine ⟨fun i => -σ i, fun i j => ?_⟩
      change (ι.f2 i j).toFun (αc i j) - β.1 i j = cechD0 B (fun u => -σ u) i j
      rw [hαc i j, sub_sub_cancel_left]
      unfold cechD0
      rw [kLin_map_neg, kLin_map_neg, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    · rintro ⟨a, ha⟩
      rw [← ha]
      induction a using Quotient.ind with | _ α =>
      apply Quotient.sound
      refine ⟨fun _ => 0, fun i j => ?_⟩
      change (π.f2 i j).toFun ((ι.f2 i j).toFun (α.1 i j)) - 0 = cechD0 C (fun _ => 0) i j
      unfold cechD0
      rw [(hse.exact2 i j ((ι.f2 i j).toFun (α.1 i j))).2 ⟨α.1 i j, rfl⟩,
        sub_zero, kLin_map_zero, kLin_map_zero, sub_zero]

/-! ### 3. Part 2: Borel-Weil-Bott 1-Dimensional Criterion for `δ` -/

private lemma part2_bwb_criterion (K : Type*) [Field K] (I : Type*)
    (A B C : CoverPresheaf K I) (ι : CoverMap A B) (π : CoverMap B C)
    (δ : KLin (CechH0 C) (CechH1 A))
    (c₀ : (CechH0 C).carrier) (a₀ : (CechH1 A).carrier)
    (hse : ShortExactCover ι π) (hδ : IsCechConnecting ι π δ)
    (hA0 : ∀ a : (CechH0 A).carrier, a = 0)
    (hC1 : ∀ c : (CechH1 C).carrier, c = 0)
    (hc₀ : IsOneDim (CechH0 C) c₀)
    (ha₀ : IsOneDim (CechH1 A) a₀) :
    (δ.toFun c₀ = 0 ↔ ∃ b : (CechH0 B).carrier, (cechH0Map π).toFun b = c₀) ∧
    (δ.toFun c₀ ≠ 0 ↔ Function.Bijective δ.toFun) ∧
    (Function.Bijective δ.toFun ↔
      (∀ b : (CechH0 B).carrier, b = 0) ∧ (∀ b : (CechH1 B).carrier, b = 0)) := by
  rcases part1_cech_exact K I A B C ι π hse with
    ⟨δ₀, _, huniq, _, hexB0, hexC0, hexA1, hexB1⟩
  have hδeq : ∀ c, δ.toFun c = δ₀.toFun c := huniq δ hδ
  have hexC0' : ∀ c, δ.toFun c = 0 ↔ ∃ b, (cechH0Map π).toFun b = c := fun c => by
    rw [hδeq c]; exact hexC0 c
  have hexA1' : ∀ a, (cechH1Map ι).toFun a = 0 ↔ ∃ c, δ.toFun c = a := fun a => by
    constructor
    · intro h; rcases (hexA1 a).1 h with ⟨c, hc⟩; exact ⟨c, by rw [hδeq c, hc]⟩
    · rintro ⟨c, hc⟩; exact (hexA1 a).2 ⟨c, by rw [← hδeq c, hc]⟩
  refine ⟨hexC0' c₀, ?_, ?_⟩
  · -- δ(c₀) ≠ 0 ↔ Bijective δ
    constructor
    · intro hne
      rcases ha₀.2 (δ.toFun c₀) with ⟨lam, hlam⟩
      have hlam_ne : lam ≠ 0 := by
        intro h0
        apply hne
        rw [hlam, h0, kSpace_zero_smul]
      constructor
      · intro x y hxy
        rcases hc₀.2 (x - y) with ⟨t, ht⟩
        have h0 : δ.toFun (x - y) = 0 := by
          rw [kLin_map_sub, hxy, sub_self]
        rw [ht, δ.map_smul, hlam, ← (CechH1 A).mul_smul] at h0
        have ht0 : t = 0 := by
          by_contra htne
          have hmul_ne : t * lam ≠ 0 := mul_ne_zero htne hlam_ne
          have ha0_eq : a₀ = 0 := by
            calc a₀ = (CechH1 A).smul 1 a₀ := ((CechH1 A).one_smul a₀).symm
              _ = (CechH1 A).smul ((t * lam)⁻¹ * (t * lam)) a₀ := by rw [inv_mul_cancel₀ hmul_ne]
              _ = (CechH1 A).smul (t * lam)⁻¹ ((CechH1 A).smul (t * lam) a₀) := (CechH1 A).mul_smul _ _ _
              _ = (CechH1 A).smul (t * lam)⁻¹ 0 := by rw [h0]
              _ = 0 := kSpace_smul_zero _ _
          exact ha₀.1 ha0_eq
        rw [ht0, kSpace_zero_smul] at ht
        exact sub_eq_zero.1 ht
      · intro y
        rcases ha₀.2 y with ⟨mu, hmu⟩
        refine ⟨(CechH0 C).smul (mu * lam⁻¹) c₀, ?_⟩
        rw [δ.map_smul, hlam, ← (CechH1 A).mul_smul, mul_assoc, inv_mul_cancel₀ hlam_ne,
          mul_one, ← hmu]
    · intro hbij h0
      exact hc₀.1 (hbij.1 (by rw [h0, kLin_map_zero]))
  · -- Bijective δ ↔ H^0(B) = 0 ∧ H^1(B) = 0
    constructor
    · intro hbij
      constructor
      · intro b
        have hπ0 : (cechH0Map π).toFun b = 0 := by
          apply hbij.1
          rw [kLin_map_zero]
          exact (hexC0' ((cechH0Map π).toFun b)).2 ⟨b, rfl⟩
        rcases (hexB0 b).1 hπ0 with ⟨a, ha⟩
        rw [← ha, hA0 a, kLin_map_zero]
      · intro b
        rcases (hexB1 b).1 (hC1 _) with ⟨a, ha⟩
        rcases hbij.2 a with ⟨c, hc⟩
        rw [← ha]
        exact (hexA1' a).2 ⟨c, hc⟩
    · rintro ⟨hB0, hB1⟩
      constructor
      · intro x y hxy
        have h0 : δ.toFun (x - y) = 0 := by rw [kLin_map_sub, hxy, sub_self]
        rcases (hexC0' (x - y)).1 h0 with ⟨b, hb⟩
        rw [hB0 b, kLin_map_zero] at hb
        exact sub_eq_zero.1 hb.symm
      · intro a
        exact (hexA1' a).1 (hB1 _)

/-! ### 4. Part 3: Type `B_ℓ` Orthogonal Lie Algebra `so_{2ℓ+1}(K)` and Non-Splitting -/

private lemma finSum_zero {K : Type*} [Field K] :
    ∀ {n : ℕ} (f : Fin n → K), (∀ i, f i = 0) → finSum f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    unfold finSum
    rw [finSum_zero (fun i : Fin n => f i.castSucc) (fun i => hf i.castSucc),
      hf (Fin.last n), add_zero]

private lemma finSum_eq_single {K : Type*} [Field K] :
    ∀ {n : ℕ} (f : Fin n → K) (k : Fin n), (∀ i, i ≠ k → f i = 0) → finSum f = f k
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, f, k, hf => by
    unfold finSum
    by_cases hk : k = Fin.last n
    · subst hk
      rw [finSum_zero (fun i : Fin n => f i.castSucc) (fun i => hf i.castSucc (fun h => Nat.ne_of_lt i.2 (congrArg Fin.val h))),
        zero_add]
    · have hlt : k.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 k.2) (fun h => hk (Fin.ext h))
      let k' : Fin n := ⟨k.1, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      rw [hf (Fin.last n) (Ne.symm hk), add_zero,
        finSum_eq_single (fun i : Fin n => f i.castSucc) k' (fun i hi =>
          hf i.castSucc (fun heq => hi (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) (heq.trans hk'.symm))))),
        hk']

private lemma alpha2Weight_cases {l : ℕ} (hl : 2 ≤ l) (a : Fin (2 * l + 1)) :
    (alpha2Weight l a = 1 ↔ a.1 < 2) ∧
    (alpha2Weight l a = 0 ↔ 2 ≤ a.1 ∧ a.1 < 2 * l - 1) ∧
    (alpha2Weight l a = -1 ↔ 2 * l - 1 ≤ a.1) := by
  unfold alpha2Weight
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : a.1 < 2
    · simp [h1]
    · by_cases h2 : a.1 < 2 * l - 1 <;> simp [h1, h2]
  · by_cases h1 : a.1 < 2
    · simp [h1]; omega
    · by_cases h2 : a.1 < 2 * l - 1
      · simp [h1, h2]; omega
      · simp [h1, h2]
  · by_cases h1 : a.1 < 2
    · simp [h1]; omega
    · by_cases h2 : a.1 < 2 * l - 1
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

private lemma alpha2Weight_diff_neg2 {l : ℕ} (hl : 2 ≤ l) (a b : Fin (2 * l + 1)) :
    alpha2Weight l a - alpha2Weight l b = -2 ↔ 2 * l - 1 ≤ a.1 ∧ b.1 < 2 := by
  have ha := alpha2Weight_cases hl a
  have hb := alpha2Weight_cases hl b
  unfold alpha2Weight
  by_cases h1 : a.1 < 2 <;> by_cases h2 : a.1 < 2 * l - 1 <;>
    by_cases h3 : b.1 < 2 <;> by_cases h4 : b.1 < 2 * l - 1 <;>
    simp [h1, h2, h3, h4] <;> omega

private lemma part3_B_l_nonsplitting (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l)
    (h2 : (2 : K) ≠ 0) :
    HasGrade (-2) (lowestRootVec K l hl) ∧
    (∀ Z : SoOdd K l, HasGrade (-2) Z →
      ∃ c : K, ∀ a b, Z.1 a b = c * (lowestRootVec K l hl).1 a b) ∧
    (¬ ∃ Z : SoOdd K l, IsParabolicInvariantLift hl Z) := by
  refine ⟨?_, ?_, ?_⟩
  · -- lowestRootVec has grade -2
    intro a b hne
    dsimp only [lowestRootVec]
    have hnot : ¬ (2 * l - 1 ≤ a.1 ∧ b.1 < 2) :=
      fun h => hne ((alpha2Weight_diff_neg2 hl a b).2 h)
    have h1 : ¬ (a.1 = 2 * l - 1 ∧ b.1 = 0) := by omega
    have h2' : ¬ (a.1 = 2 * l ∧ b.1 = 1) := by omega
    rw [if_neg h1, if_neg h2']
  · -- g_{-2} is 1-dimensional spanned by lowestRootVec
    intro Z hZ
    let a₁ : Fin (2 * l + 1) := ⟨2 * l - 1, by omega⟩
    let b₀ : Fin (2 * l + 1) := ⟨0, by omega⟩
    refine ⟨Z.1 a₁ b₀, fun a b => ?_⟩
    by_cases hd : alpha2Weight l a - alpha2Weight l b = -2
    · have hab := (alpha2Weight_diff_neg2 hl a b).1 hd
      have ha_cases : a.1 = 2 * l - 1 ∨ a.1 = 2 * l := by omega
      have hb_cases : b.1 = 0 ∨ b.1 = 1 := by omega
      dsimp only [lowestRootVec]
      rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb
      · rw [if_pos ⟨ha, hb⟩, mul_one]
        have ha_eq : a = a₁ := Fin.ext ha
        have hb_eq : b = b₀ := Fin.ext hb
        rw [ha_eq, hb_eq]
      · have hnot1 : ¬ (a.1 = 2 * l - 1 ∧ b.1 = 0) := by omega
        have hnot2 : ¬ (a.1 = 2 * l ∧ b.1 = 1) := by omega
        rw [if_neg hnot1, if_neg hnot2, mul_zero]
        have hsym := Z.2 a b
        have hma : mirrorIdx l b = a := Fin.ext (by dsimp [mirrorIdx]; omega)
        have hmb : mirrorIdx l a = b := Fin.ext (by dsimp [mirrorIdx]; omega)
        rw [hma, hmb, ← two_mul] at hsym
        exact (mul_eq_zero.1 hsym).resolve_left h2
      · have hnot1 : ¬ (a.1 = 2 * l - 1 ∧ b.1 = 0) := by omega
        have hnot2 : ¬ (a.1 = 2 * l ∧ b.1 = 1) := by omega
        rw [if_neg hnot1, if_neg hnot2, mul_zero]
        have hsym := Z.2 a b
        have hma : mirrorIdx l b = a := Fin.ext (by dsimp [mirrorIdx]; omega)
        have hmb : mirrorIdx l a = b := Fin.ext (by dsimp [mirrorIdx]; omega)
        rw [hma, hmb, ← two_mul] at hsym
        exact (mul_eq_zero.1 hsym).resolve_left h2
      · have hnot1 : ¬ (a.1 = 2 * l - 1 ∧ b.1 = 0) := by omega
        rw [if_neg hnot1, if_pos ⟨ha, hb⟩, mul_neg, mul_one]
        have hsym := Z.2 a b
        have hma : mirrorIdx l b = a₁ := Fin.ext (by dsimp [mirrorIdx, a₁]; omega)
        have hmb : mirrorIdx l a = b₀ := Fin.ext (by dsimp [mirrorIdx, b₀]; omega)
        rw [hma, hmb] at hsym
        exact eq_neg_of_add_eq_zero_left hsym
    · rw [hZ a b hd]
      have hnot : ¬ (2 * l - 1 ≤ a.1 ∧ b.1 < 2) :=
        fun h => hd ((alpha2Weight_diff_neg2 hl a b).2 h)
      dsimp only [lowestRootVec]
      have h1 : ¬ (a.1 = 2 * l - 1 ∧ b.1 = 0) := by omega
      have h2' : ¬ (a.1 = 2 * l ∧ b.1 = 1) := by omega
      rw [if_neg h1, if_neg h2', mul_zero]
  · -- No p-invariant lift of E_{-θ} in g/p
    rintro ⟨Z, hproj, hinv⟩
    let X : SoOdd K l :=
      ⟨fun a b =>
        if a.1 = 0 ∧ b.1 = 2 then 1
        else if a.1 = 2 * l - 2 ∧ b.1 = 2 * l then -1
        else 0,
       fun a b => by
        dsimp only [mirrorIdx]
        by_cases h1 : a.1 = 0 ∧ b.1 = 2
        · have h2' : 2 * l - b.1 = 2 * l - 2 ∧ 2 * l - a.1 = 2 * l := by omega
          have h1' : ¬ (2 * l - b.1 = 0 ∧ 2 * l - a.1 = 2) := by omega
          rw [if_pos h1, if_neg h1', if_pos h2', add_neg_cancel]
        · rw [if_neg h1]
          by_cases h2' : a.1 = 2 * l - 2 ∧ b.1 = 2 * l
          · have h1' : 2 * l - b.1 = 0 ∧ 2 * l - a.1 = 2 := by omega
            rw [if_pos h2', if_pos h1', neg_add_cancel]
          · have h1' : ¬ (2 * l - b.1 = 0 ∧ 2 * l - a.1 = 2) := by omega
            have h2'' : ¬ (2 * l - b.1 = 2 * l - 2 ∧ 2 * l - a.1 = 2 * l) := by omega
            rw [if_neg h2', if_neg h1', if_neg h2'', add_zero]⟩
    have hXgrade : HasGrade 1 X := by
      intro a b hne
      dsimp only [X]
      have hnot1 : ¬ (a.1 = 0 ∧ b.1 = 2) := by
        rintro ⟨ha, hb⟩
        apply hne
        have hwa : alpha2Weight l a = 1 := (alpha2Weight_cases hl a).1.2 (by omega)
        have hwb : alpha2Weight l b = 0 := (alpha2Weight_cases hl b).2.1.2 (by omega)
        omega
      have hnot2 : ¬ (a.1 = 2 * l - 2 ∧ b.1 = 2 * l) := by
        rintro ⟨ha, hb⟩
        apply hne
        have hwa : alpha2Weight l a = 0 := (alpha2Weight_cases hl a).2.1.2 (by omega)
        have hwb : alpha2Weight l b = -1 := (alpha2Weight_cases hl b).2.2.2 (by omega)
        omega
      rw [if_neg hnot1, if_neg hnot2]
    let a₀ : Fin (2 * l + 1) := ⟨2 * l - 1, by omega⟩
    let b₀ : Fin (2 * l + 1) := ⟨2, by omega⟩
    let c₀ : Fin (2 * l + 1) := ⟨0, by omega⟩
    have hneg_deg : alpha2Weight l a₀ - alpha2Weight l b₀ < 0 := by
      have hwa : alpha2Weight l a₀ = -1 := (alpha2Weight_cases hl a₀).2.2.2 (by dsimp [a₀]; omega)
      have hwb : alpha2Weight l b₀ = 0 := (alpha2Weight_cases hl b₀).2.1.2 (by dsimp [b₀]; omega)
      omega
    have hbr0 : matBracket X.1 Z.1 a₀ b₀ = 0 := hinv X hXgrade a₀ b₀ hneg_deg
    have hXZ : matMul X.1 Z.1 a₀ b₀ = 0 := by
      unfold matMul
      apply finSum_zero
      intro c
      have hXa : X.1 a₀ c = 0 := by
        dsimp only [X, a₀]
        have h1 : ¬ (2 * l - 1 = 0 ∧ c.1 = 2) := by omega
        have h2' : ¬ (2 * l - 1 = 2 * l - 2 ∧ c.1 = 2 * l) := by omega
        rw [if_neg h1, if_neg h2']
      rw [hXa, zero_mul]
    have hZX : matMul Z.1 X.1 a₀ b₀ = 1 := by
      unfold matMul
      rw [finSum_eq_single _ c₀ (fun c hc => by
        have hXc : X.1 c b₀ = 0 := by
          dsimp only [X, b₀]
          have h1 : ¬ (c.1 = 0 ∧ 2 = 2) := fun h => hc (Fin.ext h.1)
          have h2' : ¬ (c.1 = 2 * l - 2 ∧ 2 = 2 * l) := by omega
          rw [if_neg h1, if_neg h2']
        rw [hXc, mul_zero])]
      have hXc0 : X.1 c₀ b₀ = 1 := by
        dsimp only [X, c₀, b₀]
        rw [if_pos ⟨rfl, rfl⟩]
      have hZa0c0 : Z.1 a₀ c₀ = 1 := by
        have hp := congrFun (congrFun hproj a₀) c₀
        unfold projDegNeg2 at hp
        have hdeg : alpha2Weight l a₀ - alpha2Weight l c₀ = -2 :=
          (alpha2Weight_diff_neg2 hl a₀ c₀).2 (by dsimp [a₀, c₀]; omega)
        rw [if_pos hdeg] at hp
        rw [hp]
        dsimp only [lowestRootVec, a₀, c₀]
        rw [if_pos ⟨rfl, rfl⟩]
      rw [hZa0c0, hXc0, mul_one]
    unfold matBracket at hbr0
    rw [hXZ, hZX, zero_sub, neg_eq_zero] at hbr0
    exact one_ne_zero hbr0

/-! ### 5. Part 4: Vanishing of `H^0(T_X(-1))` and `H^1(T_X(-1))` -/

private lemma part4_vanishing (K : Type*) [Field K] (l : ℕ) (hl : 2 ≤ l) (h2 : (2 : K) ≠ 0)
    (I : Type*) (A B C : CoverPresheaf K I)
    (ι : CoverMap A B) (π : CoverMap B C) (δ : KLin (CechH0 C) (CechH1 A))
    (c₀ : (CechH0 C).carrier) (a₀ : (CechH1 A).carrier)
    (hse : ShortExactCover ι π) (hδ : IsCechConnecting ι π δ)
    (hA0 : ∀ a : (CechH0 A).carrier, a = 0)
    (hC1 : ∀ c : (CechH1 C).carrier, c = 0)
    (hc₀ : IsOneDim (CechH0 C) c₀)
    (ha₀ : IsOneDim (CechH1 A) a₀)
    (hequiv : (∃ b : (CechH0 B).carrier, (cechH0Map π).toFun b = c₀) →
      ∃ Z : SoOdd K l, IsParabolicInvariantLift hl Z) :
    Function.Bijective δ.toFun ∧
    (∀ b : (CechH0 B).carrier, b = 0) ∧
    (∀ b : (CechH1 B).carrier, b = 0) := by
  rcases part2_bwb_criterion K I A B C ι π δ c₀ a₀ hse hδ hA0 hC1 hc₀ ha₀ with
    ⟨hcrit_zero, hcrit_bij, hcrit_van⟩
  have hnolift := (part3_B_l_nonsplitting K l hl h2).2.2
  have hδne : δ.toFun c₀ ≠ 0 := fun h0 => hnolift (hequiv (hcrit_zero.1 h0))
  have hbij : Function.Bijective δ.toFun := hcrit_bij.1 hδne
  exact ⟨hbij, hcrit_van.1 hbij⟩

private theorem main_proved : type_of% @OMA.S_mo_298654.main :=
  ⟨part1_cech_exact, part2_bwb_criterion, part3_B_l_nonsplitting, part4_vanishing⟩

end OMA.P_mo_298654

theorem OMA.solution : type_of% @OMA.S_mo_298654.main := OMA.P_mo_298654.main_proved
