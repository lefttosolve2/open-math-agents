import OMAStatements.S_mo_228883


noncomputable section

def zz1 {R : Type} [CommRing R] (k : ℤ) (f : ℤ →₀ R) : ℤ →₀ R :=
  Finsupp.mapDomain (· + k) f

lemma zz2 {R : Type} [CommRing R] (f : ℤ →₀ R) :
    zz1 0 f = f := by
  have h : (fun x : ℤ => x + 0) = id := by ext x; simp
  rw [zz1, h, Finsupp.mapDomain_id]

lemma zz3 {R : Type} [CommRing R] (k₁ k₂ : ℤ) (f : ℤ →₀ R) :
    zz1 (k₁ + k₂) f = zz1 k₁ (zz1 k₂ f) := by
  rw [zz1, zz1, zz1, ← Finsupp.mapDomain_comp]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

lemma zz4 {R : Type} [CommRing R] (k : ℤ) :
    zz1 k (0 : ℤ →₀ R) = 0 := by
  simp [zz1]

lemma zz5 {R : Type} [CommRing R] (k : ℤ) (f g : ℤ →₀ R) :
    zz1 k (f + g) = zz1 k f + zz1 k g := by
  simp [zz1, Finsupp.mapDomain_add]

lemma zz6 {R : Type} [CommRing R] (k : ℤ) (f : ℤ →₀ R) :
    zz1 k (-f) = -zz1 k f := by
  ext x
  have h := congrFun (congrArg DFunLike.coe (zz5 k (-f) f)) x
  rw [neg_add_cancel, zz4] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma zz7 {R : Type} [CommRing R] (k i : ℤ) (c : R) :
    zz1 k (Finsupp.single i c) = Finsupp.single (i + k) c := by
  simp [zz1]

lemma zz8 {R : Type} [CommRing R] (k i : ℤ) (f : ℤ →₀ R) :
    zz1 k f (i + k) = f i :=
  Finsupp.mapDomain_apply (add_left_injective k) f i

lemma zz9 {R : Type} [CommRing R] {k j : ℤ} {f : ℤ →₀ R}
    (hj : j ∈ (zz1 k f).support) : ∃ i ∈ f.support, j = i + k := by
  have hm : j ∈ Finset.image (· + k) f.support := Finsupp.mapDomain_support hj
  rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

structure W (R : Type) [Zero R] where
  f : ℤ →₀ R
  k : ℤ

lemma W.ext {R : Type} [Zero R] {p q : W R} (hf : p.f = q.f) (hk : p.k = q.k) :
    p = q := by
  cases p; cases q; cases hf; cases hk; rfl

lemma W.ext_iff {R : Type} [Zero R] {p q : W R} :
    p = q ↔ p.f = q.f ∧ p.k = q.k := by
  cases p; cases q; simp

def zz10 {R : Type} [CommRing R] (p q : W R) : W R :=
  ⟨p.f + zz1 p.k q.f, p.k + q.k⟩

def zz11 {R : Type} [CommRing R] : W R := ⟨0, 0⟩

def zz12 {R : Type} [CommRing R] (p : W R) : W R :=
  ⟨-zz1 (-p.k) p.f, -p.k⟩

lemma zz13 {R : Type} [CommRing R] (p q r : W R) :
    zz10 (zz10 p q) r = zz10 p (zz10 q r) := by
  apply W.ext
  · simp [zz10, zz5, zz3, add_assoc]
  · simp [zz10, add_assoc]

lemma zz14 {R : Type} [CommRing R] (p : W R) :
    zz10 zz11 p = p := by
  apply W.ext <;> simp [zz10, zz11, zz2]

lemma zz15 {R : Type} [CommRing R] (p : W R) :
    zz10 p zz11 = p := by
  apply W.ext <;> simp [zz10, zz11, zz4]

lemma zz16 {R : Type} [CommRing R] (p : W R) :
    zz10 (zz12 p) p = zz11 := by
  apply W.ext <;> simp [zz10, zz12, zz11]

private instance W.instGroup {R : Type} [CommRing R] : Group (W R) where
  mul := zz10
  one := zz11
  inv := zz12
  mul_assoc := zz13
  one_mul := zz14
  mul_one := zz15
  inv_mul_cancel := zz16

lemma W.mul_def {R : Type} [CommRing R] (p q : W R) :
    p * q = ⟨p.f + zz1 p.k q.f, p.k + q.k⟩ := rfl

lemma W.one_def {R : Type} [CommRing R] : (1 : W R) = ⟨0, 0⟩ := rfl

lemma W.inv_def {R : Type} [CommRing R] (p : W R) :
    p⁻¹ = ⟨-zz1 (-p.k) p.f, -p.k⟩ := rfl

lemma W.pow_fst_zero {R : Type} [CommRing R] (f g : ℤ →₀ R) :
    (⟨f, 0⟩ : W R) * ⟨g, 0⟩ = ⟨f + g, 0⟩ := by
  simp [W.mul_def, zz2]

lemma W.zpow_shift_gen {R : Type} [CommRing R] (k : ℤ) :
    (⟨0, 1⟩ : W R) ^ k = ⟨0, k⟩ := by
  have h1 : ∀ n : ℕ, (⟨0, 1⟩ : W R) ^ n = ⟨0, n⟩ := by
    intro n
    induction n with
    | zero => simp [W.one_def]
    | succ n ih =>
      rw [pow_succ, ih, W.mul_def, zz4]
      exact W.ext (by simp) (by simp [Nat.cast_succ])
  rcases k with n | n
  · exact h1 n
  · rw [zpow_negSucc, h1 (n + 1), W.inv_def, zz4, neg_zero]
    rfl

lemma W.zpow_single_gen {R : Type} [CommRing R] (k c : ℤ) :
    (⟨Finsupp.single k (1 : R), 0⟩ : W R) ^ c = ⟨Finsupp.single k (c : R), 0⟩ := by
  have h1 : ∀ n : ℕ, (⟨Finsupp.single k (1 : R), 0⟩ : W R) ^ n =
      ⟨Finsupp.single k (n : R), 0⟩ := by
    intro n
    induction n with
    | zero => simp [W.one_def]
    | succ n ih =>
      rw [pow_succ, ih, W.pow_fst_zero, ← Finsupp.single_add, Nat.cast_succ]
  rcases c with n | n
  · simpa using h1 n
  · rw [zpow_negSucc, h1 (n + 1), W.inv_def, neg_zero, zz2]
    dsimp only
    rw [← Finsupp.single_neg, Int.cast_negSucc]

lemma W.conj_single {R : Type} [CommRing R] (k : ℤ) :
    (⟨0, 1⟩ : W R) ^ k * ⟨Finsupp.single 0 (1 : R), 0⟩ * ((⟨0, 1⟩ : W R) ^ k)⁻¹ =
      ⟨Finsupp.single k 1, 0⟩ := by
  rw [W.zpow_shift_gen, W.inv_def, W.mul_def, W.mul_def]
  simp [zz4, zz7]

def W.gen {R : Type} [CommRing R] : Fin 2 → W R
  | 0 => ⟨Finsupp.single 0 1, 0⟩
  | 1 => ⟨0, 1⟩

def W.phi (R : Type) [CommRing R] : FreeGroup (Fin 2) →* W R :=
  FreeGroup.lift W.gen

lemma W.phi_surjective {R : Type} [CommRing R]
    (hcast : Function.Surjective (Int.cast : ℤ → R)) :
    Function.Surjective (W.phi R) := by
  have in_range_single : ∀ (k : ℤ) (r : R),
      (⟨Finsupp.single k r, 0⟩ : W R) ∈ Set.range (W.phi R) := by
    intro k r
    rcases hcast r with ⟨c, rfl⟩
    have ha : (⟨Finsupp.single 0 (1 : R), 0⟩ : W R) ∈ Set.range (W.phi R) :=
      ⟨FreeGroup.of 0, by simp [W.phi, W.gen]⟩
    have ht : (⟨0, 1⟩ : W R) ∈ Set.range (W.phi R) :=
      ⟨FreeGroup.of 1, by simp [W.phi, W.gen]⟩
    rcases ha with ⟨wa, hwa⟩
    rcases ht with ⟨wt, hwt⟩
    refine ⟨(wt ^ k * wa * (wt ^ k)⁻¹) ^ c, ?_⟩
    simp only [map_zpow, map_mul, map_inv, hwa, hwt, W.conj_single, W.zpow_single_gen]
  have in_range_fst : ∀ f : ℤ →₀ R, (⟨f, 0⟩ : W R) ∈ Set.range (W.phi R) := by
    intro f
    induction f using Finsupp.induction with
    | zero => exact ⟨1, by simp [W.one_def]⟩
    | single_add k r f _ _ ih =>
      rcases in_range_single k r with ⟨w₁, hw₁⟩
      rcases ih with ⟨w₂, hw₂⟩
      refine ⟨w₁ * w₂, ?_⟩
      rw [map_mul, hw₁, hw₂, W.pow_fst_zero]
  intro ⟨f, k⟩
  rcases in_range_fst f with ⟨wf, hwf⟩
  refine ⟨wf * (FreeGroup.of 1) ^ k, ?_⟩
  have ht : W.phi R (FreeGroup.of 1) = ⟨0, 1⟩ := by simp [W.phi, W.gen]
  rw [map_mul, map_zpow, hwf, ht, W.zpow_shift_gen, W.mul_def]
  simp [zz4]

lemma W.fg_of_surj {R : Type} [CommRing R]
    (hcast : Function.Surjective (Int.cast : ℤ → R)) : Group.FG (W R) := by
  classical
  refine ⟨⟨Finset.image W.gen Finset.univ, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  rcases W.phi_surjective hcast x with ⟨w, rfl⟩
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [W.phi, FreeGroup.lift_apply_of]
    exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | inv_of i hi =>
    rw [map_inv]
    exact Subgroup.inv_mem _ hi
  | mul x y hx hy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy

lemma zz17 (k : ℤ) (f : ℤ →₀ ℤ) :
    (zz1 k f).mapRange (Int.cast : ℤ → ZMod 2) (by simp) =
      zz1 k (f.mapRange (Int.cast : ℤ → ZMod 2) (by simp)) := by
  ext j
  have hj : j = (j - k) + k := by omega
  rw [hj, Finsupp.mapRange_apply, zz8, zz8, Finsupp.mapRange_apply]

def zz18 : W ℤ →* W (ZMod 2) where
  toFun p := ⟨p.f.mapRange Int.cast (by simp), p.k⟩
  map_one' := by simp [W.one_def]
  map_mul' p q :=
    W.ext (by simp [W.mul_def, Finsupp.mapRange_add, zz17]) rfl

lemma zz19 (p : W ℤ) :
    zz18 p = ⟨p.f.mapRange Int.cast (by simp), p.k⟩ := rfl

lemma zz20 : zz18.comp (W.phi ℤ) = W.phi (ZMod 2) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [W.phi, W.gen, zz19]

lemma zz21 :
    ¬ ∃ f : W (ZMod 2) →* W ℤ, Function.Surjective f := by
  rintro ⟨f, hf⟩
  have h2_zero : ∀ p : W ℤ, p ^ 2 = 1 → p = 1 := by
    rintro ⟨g, k⟩ hp
    rw [sq, W.mul_def, W.one_def, W.ext_iff] at hp
    have hk : k = 0 := by
      have hk2 : k + k = 0 := hp.2
      omega
    subst hk
    rw [zz2, ← two_smul ℤ g] at hp
    have hg : g = 0 := by
      ext i
      have hi : (2 : ℤ) * g i = 0 := by
        simpa [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] using DFunLike.congr_fun hp.1 i
      simp only [Finsupp.zero_apply]
      omega
    subst hg
    rfl
  have hf_single : ∀ k : ℤ, f ⟨Finsupp.single k (1 : ZMod 2), 0⟩ = 1 := by
    intro k
    apply h2_zero
    rw [← map_pow, sq, W.pow_fst_zero, ← Finsupp.single_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, Finsupp.single_zero, ← W.one_def, map_one]
  have hf_fst : ∀ g : ℤ →₀ ZMod 2, f ⟨g, 0⟩ = 1 := by
    intro g
    induction g using Finsupp.induction with
    | zero => exact map_one f
    | single_add k r g _ _ ih =>
      have hr : r = 1 ∨ r = 0 := by
        fin_cases r
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases hr with rfl | rfl
      · have hsplit : (⟨Finsupp.single k (1 : ZMod 2) + g, 0⟩ : W (ZMod 2)) =
            ⟨Finsupp.single k 1, 0⟩ * ⟨g, 0⟩ := (W.pow_fst_zero _ _).symm
        rw [hsplit, map_mul, hf_single, ih, mul_one]
      · simpa using ih
  have hf_eq : ∀ p : W (ZMod 2), f p = f ⟨0, 1⟩ ^ p.k := by
    rintro ⟨g, k⟩
    have hsplit : (⟨g, k⟩ : W (ZMod 2)) = ⟨g, 0⟩ * ⟨0, 1⟩ ^ k := by
      rw [W.zpow_shift_gen, W.mul_def, zz4, add_zero, zero_add]
    conv_lhs => rw [hsplit]
    rw [map_mul, map_zpow, hf_fst, one_mul]
  have comm : ∀ x y : W ℤ, x * y = y * x := by
    intro x y
    rcases hf x with ⟨px, rfl⟩
    rcases hf y with ⟨py, rfl⟩
    rw [hf_eq px, hf_eq py, ← zpow_add, add_comm px.k py.k, zpow_add]
  have hbad := comm (⟨0, 1⟩ : W ℤ) ⟨Finsupp.single 0 1, 0⟩
  rw [W.mul_def, W.mul_def] at hbad
  dsimp only at hbad
  rw [zz4, zero_add, add_zero, zz7, zero_add, W.ext_iff] at hbad
  have h01 := congrFun (congrArg DFunLike.coe hbad.1) 1
  simp at h01

def zz22 {R : Type} [CommRing R] (L : ℕ) (f g : ℤ →₀ R) : R :=
  f.sum (fun i a => a * g (i + L))

lemma zz23 {R : Type} [CommRing R] (L : ℕ) (g : ℤ →₀ R) :
    zz22 L 0 g = 0 := by
  simp [zz22]

lemma zz24 {R : Type} [CommRing R] (L : ℕ) (f : ℤ →₀ R) :
    zz22 L f 0 = 0 := by
  simp [zz22]

lemma zz25 {R : Type} [CommRing R] (L : ℕ) (f₁ f₂ g : ℤ →₀ R) :
    zz22 L (f₁ + f₂) g = zz22 L f₁ g + zz22 L f₂ g := by
  simp only [zz22]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma zz26 {R : Type} [CommRing R] (L : ℕ) (f g₁ g₂ : ℤ →₀ R) :
    zz22 L f (g₁ + g₂) = zz22 L f g₁ + zz22 L f g₂ := by
  simp only [zz22, Finsupp.sum, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

lemma zz27 {R : Type} [CommRing R] (L : ℕ) (f g : ℤ →₀ R) :
    zz22 L (-f) g = -zz22 L f g := by
  have h := zz25 L (-f) f g
  rw [neg_add_cancel, zz23] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma zz28 {R : Type} [CommRing R] (L : ℕ) (k : ℤ) (f g : ℤ →₀ R) :
    zz22 L (zz1 k f) (zz1 k g) = zz22 L f g := by
  simp only [zz22, zz1]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finsupp.sum_congr ?_
  intro i _
  rw [add_right_comm i k (L : ℤ), Finsupp.mapDomain_apply (add_left_injective k)]

lemma zz29 {R : Type} [CommRing R] {L B₁ B₂ : ℕ}
    {f g : ℤ →₀ R} (hf : ∀ i ∈ f.support, i.natAbs ≤ B₁)
    (hg : ∀ j ∈ g.support, j.natAbs ≤ B₂) (hL : B₁ + B₂ < L) :
    zz22 L f g = 0 := by
  simp only [zz22, Finsupp.sum]
  refine Finset.sum_eq_zero ?_
  intro i hi
  by_cases hgi : i + (L : ℤ) ∈ g.support
  · have h1 := hf i hi
    have h2 := hg (i + L) hgi
    omega
  · simp [Finsupp.notMem_support_iff.mp hgi]

lemma zz30 {R : Type} [CommRing R] {L : ℕ} (hL : 0 < L) :
    zz22 L (Finsupp.single (L : ℤ) (1 : R)) (Finsupp.single 0 1) = 0 ∧
    zz22 L (Finsupp.single (0 : ℤ) (1 : R)) (Finsupp.single (L : ℤ) 1) = 1 := by
  constructor
  · rw [zz22, Finsupp.sum_single_index (by simp), one_mul, Finsupp.single_apply,
      if_neg (by omega)]
  · simp [zz22]

structure E (_L : ℕ) (R : Type) [Zero R] where
  f : ℤ →₀ R
  z : R
  k : ℤ

lemma E.ext {L : ℕ} {R : Type} [Zero R] {p q : E L R}
    (hf : p.f = q.f) (hz : p.z = q.z) (hk : p.k = q.k) : p = q := by
  cases p; cases q; cases hf; cases hz; cases hk; rfl

def zz31 {L : ℕ} {R : Type} [CommRing R] (p q : E L R) : E L R :=
  ⟨p.f + zz1 p.k q.f, p.z + q.z + zz22 L p.f (zz1 p.k q.f), p.k + q.k⟩

def zz32 {L : ℕ} {R : Type} [CommRing R] (p : E L R) : E L R :=
  ⟨-zz1 (-p.k) p.f, -p.z + zz22 L p.f p.f, -p.k⟩

def zz33 {L : ℕ} {R : Type} [CommRing R] : E L R := ⟨0, 0, 0⟩

lemma zz34 {L : ℕ} {R : Type} [CommRing R] (p q r : E L R) :
    zz31 (zz31 p q) r = zz31 p (zz31 q r) := by
  apply E.ext
  · simp [zz31, zz5, zz3, add_assoc]
  · simp only [zz31, zz25, zz26, zz5, ← zz3]
    rw [zz3, zz28 L p.k q.f (zz1 q.k r.f)]
    ring
  · simp [zz31, add_assoc]

lemma zz35 {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    zz31 zz33 p = p := by
  apply E.ext <;> simp [zz31, zz33, zz2, zz23]

lemma zz36 {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    zz31 p zz33 = p := by
  apply E.ext <;> simp [zz31, zz33, zz4, zz24]

lemma zz37 {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    zz31 (zz32 p) p = zz33 := by
  apply E.ext
  · simp [zz31, zz32, zz33]
  · simp [zz31, zz32, zz33, zz27, zz28]
  · simp [zz31, zz32, zz33]

private instance E.instGroup {L : ℕ} {R : Type} [CommRing R] : Group (E L R) where
  mul := zz31
  one := zz33
  inv := zz32
  mul_assoc := zz34
  one_mul := zz35
  mul_one := zz36
  inv_mul_cancel := zz37

lemma E.mul_def {L : ℕ} {R : Type} [CommRing R] (p q : E L R) :
    p * q = ⟨p.f + zz1 p.k q.f, p.z + q.z + zz22 L p.f (zz1 p.k q.f), p.k + q.k⟩ :=
  rfl

lemma E.one_def {L : ℕ} {R : Type} [CommRing R] : (1 : E L R) = ⟨0, 0, 0⟩ := rfl

lemma E.inv_def {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    p⁻¹ = ⟨-zz1 (-p.k) p.f, -p.z + zz22 L p.f p.f, -p.k⟩ := rfl

def zz38 {L : ℕ} {R : Type} [CommRing R] : E L R →* W R where
  toFun p := ⟨p.f, p.k⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def zz39 {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) : FreeGroup (Fin m) →* E L R :=
  FreeGroup.lift (fun i => ⟨(φ (.of i)).f, 0, (φ (.of i)).k⟩)

lemma zz40 {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) : zz38.comp (zz39 (L := L) φ) = φ := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp [zz39, zz38]
  exact W.ext rfl rfl

lemma zz41 {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) (w : FreeGroup (Fin m)) :
    (zz39 (L := L) φ w).f = (φ w).f :=
  congrArg W.f (DFunLike.congr_fun (zz40 φ) w)

lemma zz42 {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) (w : FreeGroup (Fin m)) :
    (zz39 (L := L) φ w).k = (φ w).k :=
  congrArg W.k (DFunLike.congr_fun (zz40 φ) w)

lemma zz43 {m : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) (w : FreeGroup (Fin m)) :
    ∃ B : ℕ, (∀ i ∈ (φ w).f.support, i.natAbs ≤ B) ∧
      ∀ L : ℕ, B < L → (zz39 (L := L) φ w).z = 0 := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0, ?_, ?_⟩
    · simp [map_one, W.one_def]
    · intro L _
      simp [map_one, E.one_def]
  | of j =>
    refine ⟨(φ (.of j)).f.support.sup Int.natAbs, ?_, ?_⟩
    · intro i hi
      exact Finset.le_sup hi
    · intro L _
      simp [zz39]
  | inv_of j _ =>
    set p := φ (.of j)
    set B0 := p.f.support.sup Int.natAbs
    refine ⟨2 * B0 + p.k.natAbs, ?_, ?_⟩
    · intro i hi
      rw [map_inv, W.inv_def] at hi
      have hi' : i ∈ (zz1 (-p.k) p.f).support := by simpa using hi
      rcases zz9 hi' with ⟨u, hu, rfl⟩
      have huB : u.natAbs ≤ B0 := Finset.le_sup hu
      omega
    · intro L hL
      rw [map_inv, E.inv_def]
      have hz : (zz39 (L := L) φ (.of j)).z = 0 := by simp [zz39]
      rw [zz41, hz, neg_zero, zero_add]
      refine zz29 (B₁ := B0) (B₂ := B0) ?_ ?_ (by omega) <;>
        exact fun i hi => Finset.le_sup hi
  | mul x y hx hy =>
    rcases hx with ⟨Bx, hxs, hxz⟩
    rcases hy with ⟨By, hys, hyz⟩
    refine ⟨Bx + By + (φ x).k.natAbs, ?_, ?_⟩
    · intro i hi
      rw [map_mul, W.mul_def] at hi
      have hadd := Finsupp.support_add hi
      rcases Finset.mem_union.mp hadd with h1 | h2
      · have := hxs i h1
        omega
      · rcases zz9 h2 with ⟨u, hu, rfl⟩
        have := hys u hu
        omega
    · intro L hL
      rw [map_mul, E.mul_def, hxz L (by omega), hyz L (by omega), zero_add, zero_add,
        zz41, zz41, zz42]
      refine zz29 (B₁ := Bx) (B₂ := By + (φ x).k.natAbs) hxs ?_ (by omega)
      intro j hj
      rcases zz9 hj with ⟨u, hu, rfl⟩
      have := hys u hu
      omega

lemma zz44 {R : Type} [CommRing R] [Nontrivial R] :
    ¬ Group.IsFinitelyPresented (W R) := by
  intro hg
  rcases hg.out with ⟨m, φ, hφ, s, hs, hsφ⟩
  have hfin : ∀ t : Finset (FreeGroup (Fin m)),
      ∃ L0 : ℕ, ∀ r ∈ t, ∀ L : ℕ, L0 < L → (zz39 (L := L) φ r).z = 0 := by
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a t _ ih =>
      rcases ih with ⟨L1, hL1⟩
      rcases zz43 φ a with ⟨Ba, _, ha⟩
      refine ⟨max L1 Ba, ?_⟩
      intro r hr L hL
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ha L (by omega)
      · exact hL1 r hr L (by omega)
  rcases hfin hs.toFinset with ⟨L0, hL0⟩
  set L := L0 + 1
  have hL_pos : 0 < L := by omega
  have hs_ker : s ⊆ (zz39 (L := L) φ).ker := by
    intro r hr
    have hmem : r ∈ hs.toFinset := hs.mem_toFinset.mpr hr
    have hz : (zz39 (L := L) φ r).z = 0 := hL0 r hmem L (by omega)
    have hrker : φ r = 1 := by
      rw [← MonoidHom.mem_ker, ← hsφ]
      exact Subgroup.subset_normalClosure hr
    have hpi : zz38 (zz39 (L := L) φ r) = 1 := by
      have := DFunLike.congr_fun (zz40 (L := L) φ) r
      simpa using this.trans hrker
    have hf1 : (zz39 (L := L) φ r).f = 0 := congrArg W.f hpi
    have hk1 : (zz39 (L := L) φ r).k = 0 := congrArg W.k hpi
    change zz39 (L := L) φ r = ⟨0, 0, 0⟩
    exact E.ext hf1 hz hk1
  have hker_le : φ.ker ≤ (zz39 (L := L) φ).ker := by
    rw [← hsφ]
    exact Subgroup.normalClosure_le_normal hs_ker
  rcases hφ ⟨Finsupp.single 0 (1 : R), 0⟩ with ⟨wa, hwa⟩
  rcases hφ ⟨0, 1⟩ with ⟨wt, hwt⟩
  set wb := wt ^ (L : ℤ) * wa * (wt ^ (L : ℤ))⁻¹
  have hwb : φ wb = ⟨Finsupp.single (L : ℤ) 1, 0⟩ := by
    simp only [wb, map_mul, map_inv, map_zpow, hwa, hwt, W.conj_single]
  have hcomm_ker : (wb * wa) * (wa * wb)⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul φ wb wa, map_mul φ wa wb, hwb, hwa,
      W.pow_fst_zero, W.pow_fst_zero, add_comm (Finsupp.single (L : ℤ) (1 : R)) _, mul_inv_cancel]
  have hcomm_lift : zz39 (L := L) φ (wb * wa) * (zz39 (L := L) φ (wa * wb))⁻¹ = 1 := by
    rw [← map_inv, ← map_mul]
    exact hker_le hcomm_ker
  have heq : zz39 (L := L) φ wb * zz39 (L := L) φ wa =
      zz39 (L := L) φ wa * zz39 (L := L) φ wb := by
    rw [← map_mul, ← map_mul]
    exact mul_inv_eq_one.mp hcomm_lift
  have hzf := congrArg E.z heq
  simp only [E.mul_def, zz41, zz42, hwb, hwa, zz2] at hzf
  rcases zz30 (R := R) hL_pos with ⟨h0, h1⟩
  rw [h0, h1, add_zero, add_comm (zz39 (L := L) φ wb).z _] at hzf
  have hone_zero : (0 : R) = 1 := by simp at hzf
  exact zero_ne_one hone_zero

end


theorem OMA.solution : type_of% @OMA.S_mo_228883.main := by
  refine ⟨W ℤ, W (ZMod 2), inferInstance, inferInstance,
    W.fg_of_surj (fun z => ⟨z, rfl⟩),
    W.fg_of_surj ZMod.intCast_surjective,
    zz44,
    zz44,
    ⟨2, W.phi ℤ, W.phi_surjective (fun z => ⟨z, rfl⟩), ?_⟩,
    ⟨fun e => zz21 ⟨e.symm.toMonoidHom, e.symm.surjective⟩⟩,
    zz21⟩
  intro S hS
  refine ⟨W.phi (ZMod 2),
    W.phi_surjective ZMod.intCast_surjective, ?_⟩
  intro r hr
  have hrker : r ∈ (W.phi ℤ).ker := hS hr
  simp only [SetLike.mem_coe, MonoidHom.mem_ker] at hrker ⊢
  rw [← zz20, MonoidHom.comp_apply, hrker, map_one]
