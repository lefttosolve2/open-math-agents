import OMAStatements.S_mo_194247

namespace OMAPf

open OMA.S_mo_194247

noncomputable section

/-! ## The wreath product Z wr Z, copied from the merged proof of mo-228883. -/

def shift {R : Type} [CommRing R] (k : ℤ) (f : ℤ →₀ R) : ℤ →₀ R :=
  Finsupp.mapDomain (· + k) f

lemma shift_zero {R : Type} [CommRing R] (f : ℤ →₀ R) :
    shift 0 f = f := by
  have h : (fun x : ℤ => x + 0) = id := by ext x; simp
  rw [shift, h, Finsupp.mapDomain_id]

lemma shift_add_param {R : Type} [CommRing R] (k₁ k₂ : ℤ) (f : ℤ →₀ R) :
    shift (k₁ + k₂) f = shift k₁ (shift k₂ f) := by
  rw [shift, shift, shift, ← Finsupp.mapDomain_comp]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

lemma shift_map_zero {R : Type} [CommRing R] (k : ℤ) :
    shift k (0 : ℤ →₀ R) = 0 := by
  simp [shift]

lemma shift_add {R : Type} [CommRing R] (k : ℤ) (f g : ℤ →₀ R) :
    shift k (f + g) = shift k f + shift k g := by
  simp [shift, Finsupp.mapDomain_add]

lemma shift_single {R : Type} [CommRing R] (k i : ℤ) (c : R) :
    shift k (Finsupp.single i c) = Finsupp.single (i + k) c := by
  simp [shift]

structure W (R : Type) [Zero R] where
  f : ℤ →₀ R
  k : ℤ

lemma W.ext {R : Type} [Zero R] {p q : W R} (hf : p.f = q.f) (hk : p.k = q.k) :
    p = q := by
  cases p; cases q; cases hf; cases hk; rfl

def Wmul {R : Type} [CommRing R] (p q : W R) : W R :=
  ⟨p.f + shift p.k q.f, p.k + q.k⟩

def Wone {R : Type} [CommRing R] : W R := ⟨0, 0⟩

def Winv {R : Type} [CommRing R] (p : W R) : W R :=
  ⟨-shift (-p.k) p.f, -p.k⟩

lemma Wmul_assoc {R : Type} [CommRing R] (p q r : W R) :
    Wmul (Wmul p q) r = Wmul p (Wmul q r) := by
  apply W.ext
  · simp [Wmul, shift_add, shift_add_param, add_assoc]
  · simp [Wmul, add_assoc]

lemma Wone_mul {R : Type} [CommRing R] (p : W R) :
    Wmul Wone p = p := by
  apply W.ext <;> simp [Wmul, Wone, shift_zero]

lemma Wmul_one {R : Type} [CommRing R] (p : W R) :
    Wmul p Wone = p := by
  apply W.ext <;> simp [Wmul, Wone, shift_map_zero]

lemma Winv_mul_cancel {R : Type} [CommRing R] (p : W R) :
    Wmul (Winv p) p = Wone := by
  apply W.ext <;> simp [Wmul, Winv, Wone]

instance W.instGroup {R : Type} [CommRing R] : Group (W R) where
  mul := Wmul
  one := Wone
  inv := Winv
  mul_assoc := Wmul_assoc
  one_mul := Wone_mul
  mul_one := Wmul_one
  inv_mul_cancel := Winv_mul_cancel

lemma W.mul_def {R : Type} [CommRing R] (p q : W R) :
    p * q = ⟨p.f + shift p.k q.f, p.k + q.k⟩ := rfl

lemma W.one_def {R : Type} [CommRing R] : (1 : W R) = ⟨0, 0⟩ := rfl

lemma W.inv_def {R : Type} [CommRing R] (p : W R) :
    p⁻¹ = ⟨-shift (-p.k) p.f, -p.k⟩ := rfl

lemma W.zpow_shift_gen {R : Type} [CommRing R] (k : ℤ) :
    (⟨0, 1⟩ : W R) ^ k = ⟨0, k⟩ := by
  have h1 : ∀ n : ℕ, (⟨0, 1⟩ : W R) ^ n = ⟨0, n⟩ := by
    intro n
    induction n with
    | zero => simp [W.one_def]
    | succ n ih =>
      rw [pow_succ, ih, W.mul_def, shift_map_zero]
      exact W.ext (by simp) (by simp [Nat.cast_succ])
  rcases k with n | n
  · exact h1 n
  · rw [zpow_negSucc, h1 (n + 1), W.inv_def, shift_map_zero, neg_zero]
    rfl

lemma W.conj_single {R : Type} [CommRing R] (k : ℤ) :
    (⟨0, 1⟩ : W R) ^ k * ⟨Finsupp.single 0 (1 : R), 0⟩ * ((⟨0, 1⟩ : W R) ^ k)⁻¹ =
      ⟨Finsupp.single k 1, 0⟩ := by
  rw [W.zpow_shift_gen, W.inv_def, W.mul_def, W.mul_def]
  simp [shift_map_zero, shift_single]

/-! ## The map F_2 -> Z wr Z: a ↦ t, b ↦ t⁻¹ c. -/

def gen : Fin 2 → W ℤ
  | 0 => ⟨0, 1⟩
  | 1 => (⟨0, 1⟩ : W ℤ)⁻¹ * ⟨Finsupp.single 0 1, 0⟩

def phi : FreeGroup (Fin 2) →* W ℤ := FreeGroup.lift gen

lemma phi0 : phi (FreeGroup.of 0) = ⟨0, 1⟩ := by
  first
    | (simp [phi, gen]; done)
    | (rw [phi, FreeGroup.lift_apply_of] <;> rfl)
    | rfl

lemma phi1 : phi (FreeGroup.of 1) = (⟨0, 1⟩ : W ℤ)⁻¹ * ⟨Finsupp.single 0 1, 0⟩ := by
  first
    | (rw [phi, FreeGroup.lift_apply_of] <;> rfl)
    | (simp [phi, gen]; done)
    | rfl

def kHom : W ℤ →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd p.k
  map_one' := rfl
  map_mul' _ _ := rfl

lemma kHom_apply (p : W ℤ) : kHom p = Multiplicative.ofAdd p.k := rfl

def sig : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)

lemma sig_of (x : Fin 1) : sig (FreeGroup.of x) = Multiplicative.ofAdd 1 := by
  first
    | (simp only [sig, FreeGroup.lift_apply_of]; done)
    | (rw [sig, FreeGroup.lift_apply_of])
    | (simp [sig]; done)

/-! ## Values of the face maps on generators. -/

lemma d00 : d (m := 1) 0 (FreeGroup.of 0) = 1 := by
  first
    | (simp only [d, FreeGroup.lift_apply_of] <;> rfl)
    | (simp [d]; done)
    | rfl

lemma d01 : d (m := 1) 0 (FreeGroup.of 1) = FreeGroup.of 0 := by
  first
    | (simp only [d, FreeGroup.lift_apply_of] <;> rfl)
    | (simp [d]; done)
    | rfl

lemma d10 : d (m := 1) 1 (FreeGroup.of 0) = FreeGroup.of 0 := by
  first
    | (simp only [d, FreeGroup.lift_apply_of] <;> rfl)
    | (simp [d]; done)
    | rfl

lemma d11 : d (m := 1) 1 (FreeGroup.of 1) = 1 := by
  first
    | (simp only [d, FreeGroup.lift_apply_of] <;> rfl)
    | (simp [d]; done)
    | rfl

/-! ## The exponent-sum identity: k(phi x) + exp(d 0 x) = exp(d 1 x). -/

lemma hk : kHom.comp phi * sig.comp (d (m := 1) 0) = sig.comp (d (m := 1) 1) := by
  refine FreeGroup.ext_hom _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
    rw [d00, d10, phi0, kHom_apply, sig_of, map_one sig, mul_one]
    all_goals first | rfl | decide
  · simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
    rw [d01, d11, phi1, kHom_apply, sig_of, map_one sig]
    all_goals first
      | rfl
      | decide
      | (simp [W.mul_def, W.inv_def]; done)
      | (rw [W.mul_def, W.inv_def]; rfl)

lemma memE {x : FreeGroup (Fin 2)} (hx : x ∈ E 1) : (phi x).k = 0 := by
  have h1 : d (m := 1) 0 x = d (m := 1) 1 x := by
    have h := (Subgroup.mem_iInf.mp hx) 1
    exact h
  have h2 := DFunLike.congr_fun hk x
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, h1] at h2
  have h3 : kHom (phi x) = 1 := mul_eq_right.mp h2
  rw [kHom_apply] at h3
  exact ofAdd_eq_one.mp h3

/-! ## The words a^n (a b) a^{-n}, all in E 1. -/

def wd (n : ℤ) : FreeGroup (Fin 2) :=
  (FreeGroup.of 0) ^ n * (FreeGroup.of 0 * FreeGroup.of 1) * ((FreeGroup.of 0) ^ n)⁻¹

lemma wE (n : ℤ) : wd n ∈ E 1 := by
  have h : d (m := 1) 0 (wd n) = d (m := 1) 1 (wd n) := by
    simp only [wd, map_mul, map_inv, map_zpow, d00, d01, d10, d11]
    first
      | (group; done)
      | (simp only [one_zpow, one_mul, inv_one, mul_one]
         rw [← (Commute.self_zpow (FreeGroup.of (0 : Fin 1)) n).eq, mul_inv_cancel_right])
  unfold E
  refine Subgroup.mem_iInf.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show d (m := 1) 0 (wd n) = d (m := 1) 0 (wd n)
    rfl
  · show d (m := 1) 0 (wd n) = d (m := 1) 1 (wd n)
    exact h

lemma phiw (n : ℤ) : phi (wd n) = ⟨Finsupp.single n 1, 0⟩ := by
  simp only [wd, map_mul, map_inv, map_zpow, phi0, phi1, mul_inv_cancel_left]
  exact W.conj_single n

/-! ## Base elements with support in a fixed finite set form a subgroup. -/

def H (T : Finset ℤ) : Subgroup (W ℤ) where
  carrier := {p | p.k = 0 ∧ p.f.support ⊆ T}
  mul_mem' := by
    intro p q hp hq
    have hp' : p.k = 0 ∧ p.f.support ⊆ T := hp
    have hq' : q.k = 0 ∧ q.f.support ⊆ T := hq
    show p.k + q.k = 0 ∧ (p.f + shift p.k q.f).support ⊆ T
    refine ⟨by rw [hp'.1, hq'.1, add_zero], ?_⟩
    rw [hp'.1, shift_zero]
    exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset hp'.2 hq'.2)
  one_mem' := by
    show (1 : W ℤ).k = 0 ∧ (1 : W ℤ).f.support ⊆ T
    rw [W.one_def]
    exact ⟨rfl, by simp⟩
  inv_mem' := by
    intro p hp
    have hp' : p.k = 0 ∧ p.f.support ⊆ T := hp
    show -p.k = 0 ∧ (-shift (-p.k) p.f).support ⊆ T
    refine ⟨by rw [hp'.1, neg_zero], ?_⟩
    rw [hp'.1, neg_zero, shift_zero, Finsupp.support_neg]
    exact hp'.2

lemma mem_H {T : Finset ℤ} {p : W ℤ} : p ∈ H T ↔ p.k = 0 ∧ p.f.support ⊆ T := Iff.rfl

theorem main' : ¬ (E 1).FG := by
  rintro ⟨S, hS⟩
  have key : ∀ s ∈ S, s ∈ E 1 := by
    intro s hs
    rw [← hS]
    exact Subgroup.subset_closure (Finset.mem_coe.mpr hs)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (S.biUnion fun s => (phi s).f.support)
  have hle : E 1 ≤ (H (S.biUnion fun s => (phi s).f.support)).comap phi := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    have hs' : s ∈ S := Finset.mem_coe.mp hs
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    exact mem_H.mpr ⟨memE (key s hs'),
      Finset.subset_biUnion_of_mem (fun s => (phi s).f.support) hs'⟩
  have h2 : phi (wd n) ∈ H (S.biUnion fun s => (phi s).f.support) :=
    Subgroup.mem_comap.mp (hle (wE n))
  rw [phiw, mem_H] at h2
  have h3 : n ∈ (Finsupp.single n (1 : ℤ)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  exact hn (h2.2 h3)

end

end OMAPf

theorem OMA.solution : type_of% @OMA.S_mo_194247.main := by
  exact OMAPf.main'
