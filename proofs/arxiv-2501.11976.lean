import OMAStatements.S_arxiv_2501_11976

open Set
open scoped Polynomial Topology

namespace OMA.X_arxiv_2501_11976

open OMA.S_arxiv_2501_11976

noncomputable def rotate (K : Type) [Field K] : Polys K 2 →ₐ[K] Polys K 3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, MvPolynomial.X 2]

lemma rotate_real (F : Polys ℝ 2) : rotate ℝ F = surfaceEquation F := rfl

lemma rotate_eval {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    (F : Polys K 2) (x : Fin 3 → A) :
    MvPolynomial.aeval x (rotate K F) =
      MvPolynomial.aeval ![x 0 ^ 2 + x 1 ^ 2, x 2] F := by
  have h : (MvPolynomial.aeval x).comp (rotate K) =
      MvPolynomial.aeval ![x 0 ^ 2 + x 1 ^ 2, x 2] := by
    ext i
    fin_cases i <;> simp [rotate]
  exact DFunLike.congr_fun h F

lemma rotate_map (F : Polys ℝ 2) :
    MvPolynomial.map (algebraMap ℝ ℂ) (rotate ℝ F) =
      rotate ℂ (MvPolynomial.map (algebraMap ℝ ℂ) F) := by
  let c : Polys ℝ 2 →ₐ[ℝ] Polys ℂ 2 := MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  let c' : Polys ℝ 3 →ₐ[ℝ] Polys ℂ 3 := MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  have h : c'.comp (rotate ℝ) = ((rotate ℂ).restrictScalars ℝ).comp c := by
    ext i
    fin_cases i <;> simp [rotate, c, c']
  exact DFunLike.congr_fun h F

noncomputable def profile (ρ b : ℝ[X]) : Fin 2 → ℝ[X] := ![ρ, b]

noncomputable def toOne : ℝ[X] →ₐ[ℝ] Polys ℝ 1 :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1))

lemma toOne_injective : Function.Injective toOne := by
  have h : (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℝ[X]))).comp toOne =
      AlgHom.id ℝ ℝ[X] := by
    ext
    simp [toOne]
  intro f g hfg
  have hh := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℝ[X]))) hfg
  change ((MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℝ[X]))).comp toOne) f =
    ((MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℝ[X]))).comp toOne) g at hh
  simpa [h] using hh

lemma profile_toOne (ρ b : ℝ[X]) (F : Polys ℝ 2) :
    toOne (MvPolynomial.aeval (profile ρ b) F) =
      MvPolynomial.aeval ![toOne ρ, toOne b] F := by
  have h : toOne.comp (MvPolynomial.aeval (profile ρ b)) =
      MvPolynomial.aeval ![toOne ρ, toOne b] := by
    ext i
    fin_cases i <;> simp [profile]
  exact DFunLike.congr_fun h F

lemma profile_param {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : ProperParametrizes F ![toOne ρ, toOne b]) :
    (∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q) ∧
    ∃ num den : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) den ≠ 0 ∧
      MvPolynomial.aeval (profile ρ b) num =
        Polynomial.X * MvPolynomial.aeval (profile ρ b) den := by
  constructor
  · intro q
    rw [← (hF.1 q), ← profile_toOne, ← map_zero toOne, toOne_injective.eq_iff]
  · obtain ⟨num, den, hd, hn⟩ := hF.2 (0 : Fin 1)
    refine ⟨num, den, ?_, ?_⟩
    · intro hz
      rw [← profile_toOne, hz, map_zero] at hd
      contradiction
    · apply toOne_injective
      rw [profile_toOne, map_mul, profile_toOne]
      simpa [toOne] using hn

lemma profile_nonzero {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q) : F ≠ 0 := by
  intro h0
  let f : Polys ℝ 2 →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval (profile ρ b)
  have hi : Function.Injective f :=
    (injective_iff_map_eq_zero f).mpr (fun x hx => by simpa [h0] using (hF x).mp hx)
  have ht := trdeg_le_of_injective f hi
  rw [MvPolynomial.trdeg_of_isDomain, Polynomial.trdeg_of_isDomain] at ht
  norm_num at ht

noncomputable def quadratic {A : Type} [CommRing A] (s : A) : A[X] :=
  Polynomial.X ^ 2 - Polynomial.C s

lemma quadratic_monic {A : Type} [CommRing A] (s : A) : (quadratic s).Monic :=
  Polynomial.monic_X_pow_sub_C s (by decide)

lemma quadratic_degree {A : Type} [CommRing A] [Nontrivial A] (s : A) :
    (quadratic s).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C

lemma mk_linear_ne {A : Type} [CommRing A] [Nontrivial A] (s c : A) :
    AdjoinRoot.mk (quadratic s) (Polynomial.X - Polynomial.C c) ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt (quadratic_monic s)
    (Polynomial.X_sub_C_ne_zero c) (by rw [quadratic_degree, Polynomial.natDegree_X_sub_C]; decide)

lemma of_quadratic_injective {A : Type} [CommRing A] [Nontrivial A] (s : A) :
    Function.Injective (AdjoinRoot.of (quadratic s)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra h
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (quadratic_monic s)
    (Polynomial.C_ne_zero.mpr h) (by rw [quadratic_degree, Polynomial.natDegree_C]; decide) hc

lemma root_square {A : Type} [CommRing A] (s : A) :
    AdjoinRoot.root (quadratic s) ^ 2 = AdjoinRoot.of (quadratic s) s := by
  have h := AdjoinRoot.eval₂_root (quadratic s)
  conv_lhs at h => arg 3; unfold quadratic
  simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, sub_eq_zero] using h

noncomputable def atRadius {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    (f : Polys K 2 →ₐ[K] A) : Fin 3 → AdjoinRoot (quadratic (f (MvPolynomial.X 0))) :=
  ![AdjoinRoot.root (quadratic (f (MvPolynomial.X 0))), 0,
    AdjoinRoot.of _ (f (MvPolynomial.X 1))]

lemma atRadius_eval_rotate {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
    (f : Polys K 2 →ₐ[K] A) (q : Polys K 2) :
    MvPolynomial.aeval (atRadius f) (rotate K q) = AdjoinRoot.of _ (f q) := by
  rw [rotate_eval]
  let h := (IsScalarTower.toAlgHom K A (AdjoinRoot (quadratic (f (MvPolynomial.X 0))))).comp f
  have he : MvPolynomial.aeval ![atRadius f 0 ^ 2 + atRadius f 1 ^ 2, atRadius f 2] = h := by
    ext i
    fin_cases i <;> simp [atRadius, h, AdjoinRoot.algebraMap_eq, root_square]
  rw [he]
  rfl

lemma rotate_dvd {K : Type} [Field K] {A : Type} [CommRing A] [Nontrivial A] [Algebra K A]
    (f : Polys K 2 →ₐ[K] A) {F q : Polys K 2} (hF : f F = 0)
    (h : rotate K F ∣ rotate K q) : f q = 0 := by
  have hd := map_dvd (MvPolynomial.aeval (atRadius f)) h
  rw [atRadius_eval_rotate, atRadius_eval_rotate, hF, map_zero, zero_dvd_iff] at hd
  exact (of_quadratic_injective (f (MvPolynomial.X 0))) (by simpa only [map_zero] using hd)

lemma not_dvd_linear_x {K : Type} [Field K] {A : Type} [CommRing A] [Nontrivial A] [Algebra K A]
    (f : Polys K 2 →ₐ[K] A) {F : Polys K 2} (hF : f F = 0) (c d : K) :
    ¬ rotate K F ∣ (MvPolynomial.X 0 - MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X 1) := by
  intro h
  have hd := map_dvd (MvPolynomial.aeval (atRadius f)) h
  rw [atRadius_eval_rotate, hF, map_zero, zero_dvd_iff] at hd
  apply mk_linear_ne (f (MvPolynomial.X 0)) (algebraMap K A c)
  simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    atRadius, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hd
  simpa only [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K A] using hd


lemma aeval_comp {K : Type} [Field K] {A B : Type} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (g : A →ₐ[K] B) {n : ℕ} (p : Fin n → A) (q : Polys K n) :
    g (MvPolynomial.aeval p q) = MvPolynomial.aeval (fun i => g (p i)) q := by
  exact DFunLike.congr_fun (MvPolynomial.comp_aeval p g) q

lemma clear_denominator {m n : ℕ} (P : Polys ℝ m) (nums : Fin m → Polys ℝ n) (D : Polys ℝ n) :
    ∃ Q : Polys ℝ n, ∃ k : ℕ,
      ∀ {K : Type} [Field K] [Algebra ℝ K] (x : Fin n → K), MvPolynomial.aeval x D ≠ 0 →
        MvPolynomial.aeval x Q = MvPolynomial.aeval x D ^ k *
          MvPolynomial.aeval (fun i => MvPolynomial.aeval x (nums i) / MvPolynomial.aeval x D) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨MvPolynomial.C c, 0, fun _ _ => by simp⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨Q₁, k₁, h₁⟩ := ih₁
    obtain ⟨Q₂, k₂, h₂⟩ := ih₂
    refine ⟨D ^ k₂ * Q₁ + D ^ k₁ * Q₂, k₁ + k₂, fun x hx => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h₁ x hx, h₂ x hx, map_add, pow_add]
    ring
  | mul_X P j ih =>
    obtain ⟨Q, k, h⟩ := ih
    refine ⟨Q * nums j, k + 1, fun x hx => ?_⟩
    rw [map_mul, h x hx, map_mul, MvPolynomial.aeval_X, pow_succ]
    field_simp

lemma clear_eq {m n : ℕ} {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]
    {P : Polys ℝ m} {nums : Fin m → Polys ℝ n} {D Q : Polys ℝ n} {k : ℕ}
    (h : ∀ {K : Type} [Field K] [Algebra ℝ K] (x : Fin n → K), MvPolynomial.aeval x D ≠ 0 →
      MvPolynomial.aeval x Q = MvPolynomial.aeval x D ^ k *
        MvPolynomial.aeval (fun i => MvPolynomial.aeval x (nums i) / MvPolynomial.aeval x D) P)
    (x : Fin n → A) (y : Fin m → A) (hD : MvPolynomial.aeval x D ≠ 0)
    (hy : ∀ i, MvPolynomial.aeval x (nums i) = y i * MvPolynomial.aeval x D) :
    MvPolynomial.aeval x Q = MvPolynomial.aeval x D ^ k * MvPolynomial.aeval y P := by
  let φ : A →ₐ[ℝ] FractionRing A := IsScalarTower.toAlgHom ℝ A (FractionRing A)
  have hφ : Function.Injective φ := IsFractionRing.injective A _
  have hd : MvPolynomial.aeval (fun i => φ (x i)) D ≠ 0 := by
    rw [← aeval_comp]
    exact fun hz => hD (hφ (hz.trans (map_zero φ).symm))
  have he (i : Fin m) : MvPolynomial.aeval (fun i => φ (x i)) (nums i) /
      MvPolynomial.aeval (fun i => φ (x i)) D = φ (y i) := by
    rw [← aeval_comp, ← aeval_comp, hy, map_mul]
    exact mul_div_cancel_right₀ _ (by exact fun hz => hd ((aeval_comp φ x D).symm.trans hz))
  have hh := h (fun i => φ (x i)) hd
  simp_rw [he, ← aeval_comp] at hh
  apply hφ
  simpa only [map_mul, map_pow] using hh

lemma denominators_realize {n m : ℕ} {S : Polys ℝ n} {P : Fin n → Polys ℝ m}
    (hS : Parametrizes S P) (nums : Fin m → Polys ℝ n) (D : Polys ℝ n)
    (hd : MvPolynomial.aeval P D ≠ 0)
    (hn : ∀ i, MvPolynomial.aeval P (nums i) = MvPolynomial.X i * MvPolynomial.aeval P D)
    {K : Type} [Field K] [Algebra ℝ K] (x : Fin n → K)
    (hx : MvPolynomial.aeval x S = 0) (hxd : MvPolynomial.aeval x D ≠ 0) :
    ∃ y : Fin m → K, ∀ i, MvPolynomial.aeval y (P i) = x i := by
  let y : Fin m → K := fun i => MvPolynomial.aeval x (nums i) / MvPolynomial.aeval x D
  refine ⟨y, fun i => ?_⟩
  obtain ⟨Q, k, hQ⟩ := clear_denominator (P i) nums D
  have heq := clear_eq (@hQ) P MvPolynomial.X hd hn
  rw [MvPolynomial.aeval_X_left_apply] at heq
  have hz : MvPolynomial.aeval P (Q - D ^ k * MvPolynomial.X i) = 0 := by
    rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, heq, sub_self]
  have hdvd := (hS _).mp hz
  have hxz : MvPolynomial.aeval x (Q - D ^ k * MvPolynomial.X i) = 0 := by
    exact zero_dvd_iff.mp (hx ▸ map_dvd (MvPolynomial.aeval x) hdvd)
  rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, hQ x hxd, sub_eq_zero] at hxz
  exact mul_left_cancel₀ (pow_ne_zero k hxd) hxz

lemma proper_realize {S : Polys ℝ 3} {P : Fin 3 → Polys ℝ 2} (hP : ProperParametrizes S P) :
    ∃ D : Polys ℝ 3, MvPolynomial.aeval P D ≠ 0 ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x S = 0 → MvPolynomial.eval x D ≠ 0 →
        ∃ y : Fin 2 → ℝ, ∀ i, MvPolynomial.eval y (P i) = x i := by
  obtain ⟨N₀, D₀, hd₀, hn₀⟩ := hP.2 0
  obtain ⟨N₁, D₁, hd₁, hn₁⟩ := hP.2 1
  let D := D₀ * D₁
  let Ns : Fin 2 → Polys ℝ 3 := ![N₀ * D₁, N₁ * D₀]
  have hd : MvPolynomial.aeval P D ≠ 0 := by simpa [D] using mul_ne_zero hd₀ hd₁
  refine ⟨D, hd, fun x hx hxd => ?_⟩
  change MvPolynomial.aeval x S = 0 at hx
  change MvPolynomial.aeval x D ≠ 0 at hxd
  have hn (i : Fin 2) : MvPolynomial.aeval P (Ns i) = MvPolynomial.X i * MvPolynomial.aeval P D := by
    fin_cases i
    · change MvPolynomial.aeval P (N₀ * D₁) = MvPolynomial.X 0 * MvPolynomial.aeval P (D₀ * D₁)
      rw [map_mul, map_mul, hn₀, mul_assoc]
    · change MvPolynomial.aeval P (N₁ * D₀) = MvPolynomial.X 1 * MvPolynomial.aeval P (D₀ * D₁)
      rw [map_mul, map_mul, hn₁]
      ring
  exact denominators_realize hP.1 Ns D hd hn x hx hxd

lemma eval_normalization {ρ b : ℝ[X]} {F num D : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hd : MvPolynomial.aeval (profile ρ b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile ρ b) num = Polynomial.X * MvPolynomial.aeval (profile ρ b) D)
    {K : Type} [Field K] [Algebra ℝ K] (x : Fin 2 → K)
    (hx : MvPolynomial.aeval x F = 0) (hxd : MvPolynomial.aeval x D ≠ 0) :
    let t := MvPolynomial.aeval x num / MvPolynomial.aeval x D
    Polynomial.aeval t ρ = x 0 ∧ Polynomial.aeval t b = x 1 := by
  have hpf : Parametrizes F ![toOne ρ, toOne b] := by
    intro q
    rw [← profile_toOne, ← map_zero toOne, toOne_injective.eq_iff, hF]
  let ns : Fin 1 → Polys ℝ 2 := fun _ => num
  have hn₁ (i : Fin 1) : MvPolynomial.aeval ![toOne ρ, toOne b] (ns i) =
      MvPolynomial.X i * MvPolynomial.aeval ![toOne ρ, toOne b] D := by
    fin_cases i
    rw [← profile_toOne, ← profile_toOne, hn, map_mul]
    simp [toOne]
  have hdt : MvPolynomial.aeval ![toOne ρ, toOne b] D ≠ 0 := by
    rw [← profile_toOne, ← map_zero toOne]
    exact fun hz => hd (toOne_injective hz)
  let t := MvPolynomial.aeval x num / MvPolynomial.aeval x D
  have hinv (i : Fin 2) : MvPolynomial.aeval (fun _ : Fin 1 => t) (![toOne ρ, toOne b] i) = x i := by
    obtain ⟨Q, k, hQ⟩ := clear_denominator (![toOne ρ, toOne b] i) ns D
    have hh := clear_eq (@hQ) ![toOne ρ, toOne b] MvPolynomial.X hdt hn₁
    rw [MvPolynomial.aeval_X_left_apply] at hh
    have hz := (hpf (Q - D ^ k * MvPolynomial.X i)).mp (by
      rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, hh, sub_self])
    have hxz : MvPolynomial.aeval x (Q - D ^ k * MvPolynomial.X i) = 0 :=
      zero_dvd_iff.mp (hx ▸ map_dvd (MvPolynomial.aeval x) hz)
    rw [map_sub, map_mul, map_pow, MvPolynomial.aeval_X, hQ x hxd, sub_eq_zero] at hxz
    exact mul_left_cancel₀ (pow_ne_zero k hxd) hxz
  have hmap : (MvPolynomial.aeval (fun _ : Fin 1 => t)).comp toOne = Polynomial.aeval t := by
    ext
    simp [toOne]
  change Polynomial.aeval t ρ = x 0 ∧ Polynomial.aeval t b = x 1
  rw [← hmap]
  exact ⟨hinv 0, hinv 1⟩


noncomputable def liftPlane : (Polys ℝ 2)[X] →+* Polys ℝ 3 :=
  Polynomial.eval₂RingHom (rotate ℝ).toRingHom (MvPolynomial.X 1)

lemma liftPlane_C (q : Polys ℝ 2) : liftPlane (Polynomial.C q) = rotate ℝ q := by
  simp [liftPlane]

lemma liftPlane_X : liftPlane Polynomial.X = MvPolynomial.X 1 := by simp [liftPlane]

lemma liftPlane_eval {A : Type} [CommRing A] [Algebra ℝ A] (x : Fin 3 → A)
    (q : (Polys ℝ 2)[X]) :
    MvPolynomial.aeval x (liftPlane q) =
      (q.map (MvPolynomial.aeval ![x 0 ^ 2 + x 1 ^ 2, x 2]).toRingHom).eval (x 1) := by
  rw [Polynomial.eval_map]
  have h : (MvPolynomial.aeval x).toRingHom.comp liftPlane =
      Polynomial.eval₂RingHom (MvPolynomial.aeval ![x 0 ^ 2 + x 1 ^ 2, x 2]).toRingHom (x 1) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, liftPlane_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact rotate_eval c x
    · simp only [RingHom.comp_apply, liftPlane_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact MvPolynomial.aeval_X x 1
  exact DFunLike.congr_fun h q

lemma decomposition (q : Polys ℝ 3) :
    ∃ q₀ q₁ : (Polys ℝ 2)[X], q = liftPlane q₀ + MvPolynomial.X 0 * liftPlane q₁ := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C (MvPolynomial.C c), 0, ?_⟩
    rw [liftPlane_C, map_zero, mul_zero, add_zero]
    exact (MvPolynomial.aeval_C _ _).symm
  | add p q ihp ihq =>
    obtain ⟨p₀, p₁, hp⟩ := ihp
    obtain ⟨q₀, q₁, hq⟩ := ihq
    refine ⟨p₀ + q₀, p₁ + q₁, ?_⟩
    rw [map_add, map_add, hp, hq]
    ring
  | mul_X q i ih =>
    obtain ⟨q₀, q₁, hq⟩ := ih
    fin_cases i
    · refine ⟨q₁ * (Polynomial.C (MvPolynomial.X 0) - Polynomial.X ^ 2), q₀, ?_⟩
      rw [hq, map_mul, map_sub, map_pow, liftPlane_C, liftPlane_X]
      simp only [rotate, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      change (liftPlane q₀ + MvPolynomial.X 0 * liftPlane q₁) * MvPolynomial.X 0 = _
      ring
    · refine ⟨q₀ * Polynomial.X, q₁ * Polynomial.X, ?_⟩
      rw [hq, map_mul, map_mul, liftPlane_X]
      change (liftPlane q₀ + MvPolynomial.X 0 * liftPlane q₁) * MvPolynomial.X 1 = _
      ring
    · refine ⟨q₀ * Polynomial.C (MvPolynomial.X 1), q₁ * Polynomial.C (MvPolynomial.X 1), ?_⟩
      rw [hq, map_mul, map_mul, liftPlane_C]
      simp only [rotate, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      change (liftPlane q₀ + MvPolynomial.X 0 * liftPlane q₁) * MvPolynomial.X 2 = _
      ring

noncomputable def profileAt (ρ b : ℝ[X]) (t : ℝ) : Fin 2 → ℝ := ![ρ.eval t, b.eval t]

lemma eval_profileAt (ρ b : ℝ[X]) (t : ℝ) (q : Polys ℝ 2) :
    MvPolynomial.aeval (profileAt ρ b t) q = (MvPolynomial.aeval (profile ρ b) q).eval t := by
  let e : ℝ[X] →ₐ[ℝ] ℝ := Polynomial.aeval t
  have h := aeval_comp e (profile ρ b) q
  change ((MvPolynomial.aeval (profile ρ b)) q).eval t =
    MvPolynomial.aeval (fun i => e (profile ρ b i)) q at h
  have hprofile : (fun i => e (profile ρ b i)) = profileAt ρ b t := by
    funext i
    fin_cases i
    · rfl
    · rfl
  simpa only [hprofile] using h.symm

lemma normal_point {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : MvPolynomial.aeval (profile ρ b) F = 0) {x y t : ℝ}
    (hxy : x ^ 2 + y ^ 2 = ρ.eval t) :
    MvPolynomial.eval ![x, y, b.eval t] (surfaceEquation F) = 0 := by
  change MvPolynomial.aeval ![x, y, b.eval t] (rotate ℝ F) = 0
  rw [rotate_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hxy]
  change MvPolynomial.aeval (profileAt ρ b t) F = 0
  rw [eval_profileAt, hF, Polynomial.eval_zero]

lemma plane_dvd {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    {qs : (Polys ℝ 2)[X]} (hqs : ∀ j, MvPolynomial.aeval (profile ρ b) (qs.coeff j) = 0) :
    rotate ℝ F ∣ liftPlane qs := by
  conv_rhs => rw [← Polynomial.sum_monomial_eq qs, Polynomial.sum, map_sum]
  apply Finset.dvd_sum
  intro j _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, liftPlane_C]
  exact dvd_mul_of_dvd_left (map_dvd (rotate ℝ) ((hF _).mp (hqs j))) _

lemma density {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (q : Polys ℝ 3) (T : Set ℝ) (hT : T.Infinite)
    (h : ∀ t ∈ T, {y : ℝ | ∃ x : ℝ, x ≠ 0 ∧ x ^ 2 + y ^ 2 = ρ.eval t ∧
      MvPolynomial.eval ![x, y, b.eval t] q = 0 ∧
      MvPolynomial.eval ![-x, y, b.eval t] q = 0}.Infinite) :
    rotate ℝ F ∣ q := by
  obtain ⟨q₀, q₁, hq⟩ := decomposition q
  have root_polys (t : ℝ) (ht : t ∈ T) :
      q₀.map (MvPolynomial.aeval (profileAt ρ b t)).toRingHom = 0 ∧
      q₁.map (MvPolynomial.aeval (profileAt ρ b t)).toRingHom = 0 := by
    let S : Polys ℝ 2 →+* ℝ := (MvPolynomial.aeval (profileAt ρ b t)).toRingHom
    have hh (y : ℝ) (hy : y ∈ {y : ℝ | ∃ x : ℝ, x ≠ 0 ∧ x ^ 2 + y ^ 2 = ρ.eval t ∧
        MvPolynomial.eval ![x, y, b.eval t] q = 0 ∧
        MvPolynomial.eval ![-x, y, b.eval t] q = 0}) :
        (q₀.map S).eval y = 0 ∧ (q₁.map S).eval y = 0 := by
      obtain ⟨x, hx, hxy, hpos, hneg⟩ := hy
      have hvalue (z : ℝ) (hz : z ^ 2 + y ^ 2 = ρ.eval t) :
          MvPolynomial.eval ![z, y, b.eval t] q = (q₀.map S).eval y + z * (q₁.map S).eval y := by
        change MvPolynomial.aeval ![z, y, b.eval t] q = _
        rw [hq, map_add, map_mul, MvPolynomial.aeval_X, liftPlane_eval, liftPlane_eval]
        change (q₀.map (MvPolynomial.aeval ![z^2+y^2, b.eval t]).toRingHom).eval y +
          z * (q₁.map (MvPolynomial.aeval ![z^2+y^2, b.eval t]).toRingHom).eval y = _
        rw [hz]
        rfl
      rw [hvalue x hxy] at hpos
      rw [hvalue (-x) (by nlinarith)] at hneg
      have hprod : x * (q₁.map S).eval y = 0 := by linarith
      exact ⟨by linarith, (mul_eq_zero.mp hprod).resolve_left hx⟩
    exact ⟨Polynomial.eq_zero_of_infinite_isRoot _ ((h t ht).mono fun y hy => (hh y hy).1),
      Polynomial.eq_zero_of_infinite_isRoot _ ((h t ht).mono fun y hy => (hh y hy).2)⟩
  have hcoeff (r : (Polys ℝ 2)[X])
      (hr : ∀ t ∈ T, r.map (MvPolynomial.aeval (profileAt ρ b t)).toRingHom = 0) (j : ℕ) :
      MvPolynomial.aeval (profile ρ b) (r.coeff j) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hT.mono
    intro t ht
    have heq := congrArg (fun p : ℝ[X] => p.coeff j) (hr t ht)
    change ((MvPolynomial.aeval (profile ρ b)) (r.coeff j)).eval t = 0
    rw [← eval_profileAt]
    simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coeff_zero]
      using heq
  rw [hq]
  exact dvd_add (plane_dvd hF (hcoeff q₀ fun t ht => (root_polys t ht).1))
    (dvd_mul_of_dvd_right (plane_dvd hF (hcoeff q₁ fun t ht => (root_polys t ht).2)) _)

lemma positive_branch_density {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (q : Polys ℝ 3) {T : Set ℝ} (hT : T.Infinite) (hρ : ∀ t ∈ T, 0 < ρ.eval t)
    (h : ∀ t ∈ T, ∀ x y : ℝ, x ^ 2 + y ^ 2 = ρ.eval t →
      MvPolynomial.eval ![x, y, b.eval t] q = 0) :
    rotate ℝ F ∣ q := by
  apply density hF q T hT
  intro t ht
  let r := Real.sqrt (ρ.eval t)
  have hr : 0 < r := Real.sqrt_pos.mpr (hρ t ht)
  have hr2 : r ^ 2 = ρ.eval t := Real.sq_sqrt (hρ t ht).le
  apply (Set.Ioo_infinite (by linarith : -r < r)).mono
  intro y hy
  have hysq : y ^ 2 < ρ.eval t := by
    have h := mul_pos (sub_pos.mpr hy.2) (show 0 < r + y by linarith [hy.1])
    nlinarith
  let x := Real.sqrt (ρ.eval t - y ^ 2)
  have hx : 0 < x := Real.sqrt_pos.mpr (sub_pos.mpr hysq)
  have hxy : x ^ 2 + y ^ 2 = ρ.eval t := by
    dsimp [x]
    rw [Real.sq_sqrt (sub_nonneg.mpr hysq.le)]
    ring
  have hneg : (-x) ^ 2 + y ^ 2 = ρ.eval t := by simpa only [neg_sq] using hxy
  exact ⟨x, hx.ne', hxy, h t ht x y hxy, h t ht (-x) y hneg⟩


lemma complex_profile {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hf : MvPolynomial.aeval (profile ρ b) F = 0) :
    MvPolynomial.aeval ![ρ.map (algebraMap ℝ ℂ), b.map (algebraMap ℝ ℂ)]
      (MvPolynomial.map (algebraMap ℝ ℂ) F) = 0 := by
  let c : Polys ℝ 2 →ₐ[ℝ] Polys ℂ 2 := MvPolynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  let p : ℝ[X] →ₐ[ℝ] ℂ[X] := Polynomial.mapAlgHom (Algebra.ofId ℝ ℂ)
  let f : Polys ℂ 2 →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval ![ρ.map (algebraMap ℝ ℂ), b.map (algebraMap ℝ ℂ)]
  have h : (f.restrictScalars ℝ).comp c = p.comp (MvPolynomial.aeval (profile ρ b)) := by
    ext i
    fin_cases i <;> simp [f, p, c, profile]
  change ((f.restrictScalars ℝ).comp c) F = 0
  rw [h, AlgHom.comp_apply, hf, map_zero]

lemma radius_nonconstant {ρ b : ℝ[X]} {F : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    {P : Fin 3 → Polys ℂ 2}
    (hP : Parametrizes (MvPolynomial.map (algebraMap ℝ ℂ) (surfaceEquation F)) P) :
    0 < ρ.natDegree := by
  by_contra! hn
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  have hrel : F ∣ MvPolynomial.X 0 - MvPolynomial.C c := by
    apply (hF _).mp
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, profile, Matrix.cons_val_zero]
    change ρ - Polynomial.C c = 0
    rw [hc, sub_self]
  let F' := MvPolynomial.map (algebraMap ℝ ℂ) F
  let f : Polys ℂ 2 →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval ![ρ.map (algebraMap ℝ ℂ), b.map (algebraMap ℝ ℂ)]
  have hf : f F' = 0 := complex_profile ((hF F).mpr (dvd_refl F))
  have hP' : Parametrizes (rotate ℂ F') P := by
    rwa [← rotate_map, rotate_real]
  have hd := map_dvd (rotate ℂ) (map_dvd (MvPolynomial.map (algebraMap ℝ ℂ)) hrel)
  have hv := (hP' _).mpr hd
  have he : P 0 ^ 2 + P 1 ^ 2 = MvPolynomial.C ((algebraMap ℝ ℂ) c) := by
    simpa only [map_sub, MvPolynomial.map_X, MvPolynomial.map_C, rotate_eval, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero,
      MvPolynomial.algebraMap_eq, sub_eq_zero] using hv
  let z : Polys ℂ 2 := MvPolynomial.C Complex.I
  have hz : z ^ 2 = -1 := by
    dsimp [z]
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  change P 0 ^ 2 + P 1 ^ 2 = MvPolynomial.C (c : ℂ) at he
  have hprod : (P 0 + z * P 1) * (P 0 - z * P 1) = MvPolynomial.C (c : ℂ) := by
    linear_combination he - P 1 ^ 2 * hz
  have hlin (r s : ℂ) (h : P 0 - MvPolynomial.C r + MvPolynomial.C s * P 1 = 0) : False :=
    not_dvd_linear_x f hf r s ((hP' _).mp (by simpa only [map_add, map_sub, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] using h))
  by_cases hc0 : c = 0
  · rw [hc0, Complex.ofReal_zero, map_zero] at hprod
    rcases mul_eq_zero.mp hprod with h | h
    · exact hlin 0 Complex.I (by simpa only [map_zero, sub_zero] using h)
    · apply hlin 0 (-Complex.I)
      simp only [map_zero, sub_zero, map_neg, neg_mul, ← sub_eq_add_neg]
      exact h
  · have hu : IsUnit ((P 0 + z * P 1) * (P 0 - z * P 1)) := by
      rw [hprod]
      exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc0)).map MvPolynomial.C
    obtain ⟨r, _, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp ((Commute.all _ _).isUnit_mul_iff.mp hu).1
    exact hlin r Complex.I (by dsimp [z] at hr; linear_combination hr)

lemma integral_parameter {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]
    {r : ℝ[X]} (hr : 0 < r.natDegree) {t : FractionRing A} {s : A}
    (hs : Polynomial.aeval t r = algebraMap A (FractionRing A) s) :
    IsIntegral A t := by
  let c := r.leadingCoeff⁻¹
  let g := Polynomial.C c * r
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  have hc : c ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr0)
  have hmonic : g.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hr0))
  let f := g.map (algebraMap ℝ A)
  have hf : f.Monic := hmonic.map _
  have hdg : 0 < g.natDegree := by
    dsimp [g]
    rw [Polynomial.natDegree_C_mul hc]
    exact hr
  have hdf : 0 < f.natDegree := by
    dsimp [f]
    rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
  let s' := algebraMap ℝ A c * s
  refine ⟨f - Polynomial.C s', hf.sub_of_left ?_, ?_⟩
  · exact (Polynomial.degree_C_le.trans_lt ((Polynomial.natDegree_pos_iff_degree_pos).mp hdf))
  · have hm : Polynomial.aeval t f = Polynomial.aeval t g := by
      simp only [f, Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
    change Polynomial.aeval t (f - Polynomial.C s') = 0
    rw [map_sub, hm]
    simp only [g, map_mul, Polynomial.aeval_C, hs, s', IsScalarTower.algebraMap_apply ℝ A (FractionRing A),
      sub_self]

lemma polynomial_parameter {ρ b : ℝ[X]} {F num D : Polys ℝ 2} {P : Fin 3 → Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hd : MvPolynomial.aeval (profile ρ b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile ρ b) num = Polynomial.X * MvPolynomial.aeval (profile ρ b) D)
    (hρ : 0 < ρ.natDegree) (hP : Parametrizes (surfaceEquation F) P) :
    ∃ T : Polys ℝ 2,
      MvPolynomial.aeval P (rotate ℝ D) ≠ 0 ∧
      MvPolynomial.aeval P (rotate ℝ num) = T * MvPolynomial.aeval P (rotate ℝ D) ∧
      Polynomial.aeval T ρ = P 0 ^ 2 + P 1 ^ 2 ∧ Polynomial.aeval T b = P 2 := by
  let A := Polys ℝ 2
  let f : Polys ℝ 2 →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval (profile ρ b)
  have hf : f F = 0 := (hF _).mpr (dvd_refl _)
  have hdP : MvPolynomial.aeval P (rotate ℝ D) ≠ 0 := by
    intro hz
    exact hd (rotate_dvd f hf ((hP _).mp hz))
  let ψ : A →ₐ[ℝ] FractionRing A := IsScalarTower.toAlgHom ℝ A (FractionRing A)
  have hψ : Function.Injective ψ := IsFractionRing.injective A _
  let x : Fin 2 → FractionRing A := ![ψ (P 0 ^ 2 + P 1 ^ 2), ψ (P 2)]
  have hval (q : Polys ℝ 2) :
      MvPolynomial.aeval x q = ψ (MvPolynomial.aeval P (rotate ℝ q)) := by
    rw [rotate_eval, aeval_comp]
    have htuple : x = fun i => ψ (![P 0 ^ 2 + P 1 ^ 2, P 2] i) := by
      funext i
      fin_cases i <;> rfl
    rw [htuple]
  have hx : MvPolynomial.aeval x F = 0 := by
    rw [hval, rotate_real, (hP _).mpr (dvd_refl _), map_zero]
  have hxd : MvPolynomial.aeval x D ≠ 0 := by
    rw [hval, ← map_zero ψ]
    exact fun hz => hdP (hψ hz)
  let t := MvPolynomial.aeval x num / MvPolynomial.aeval x D
  have hr := eval_normalization hF hd hn x hx hxd
  change Polynomial.aeval t ρ = ψ (P 0 ^ 2 + P 1 ^ 2) ∧ Polynomial.aeval t b = ψ (P 2) at hr
  obtain ⟨T, hT⟩ := IsIntegrallyClosed.isIntegral_iff.mp (integral_parameter hρ hr.1)
  change ψ T = t at hT
  refine ⟨T, hdP, ?_, ?_, ?_⟩
  · apply hψ
    rw [map_mul, hT, ← hval, ← hval]
    exact (div_mul_cancel₀ _ hxd).symm
  · apply hψ
    rw [← Polynomial.aeval_algHom_apply, hT]
    exact hr.1
  · apply hψ
    rw [← Polynomial.aeval_algHom_apply, hT]
    exact hr.2


lemma one_eval_injective :
    Function.Injective (MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (Polynomial.X : ℝ[X]))) := by
  have h : toOne.comp (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : ℝ[X]))) =
      AlgHom.id ℝ (Polys ℝ 1) := by
    ext i
    fin_cases i
    simp [toOne]
  intro p q hpq
  have eq := congrArg (fun r : ℝ[X] => toOne r) hpq
  change (toOne.comp (MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (Polynomial.X : ℝ[X])))) p =
    (toOne.comp (MvPolynomial.aeval (R := ℝ) (fun _ : Fin 1 => (Polynomial.X : ℝ[X])))) q at eq
  simpa [h] using eq

lemma profile_dependent (u v : ℝ[X]) :
    ∃ Q : Polys ℝ 2, Q ≠ 0 ∧ MvPolynomial.aeval (profile u v) Q = 0 := by
  by_contra! h
  let f : Polys ℝ 2 →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval (profile u v)
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).mpr
    (fun q hq => by by_contra hn; exact h q hn hq)
  have ht := trdeg_le_of_injective f hi
  rw [MvPolynomial.trdeg_of_isDomain, Polynomial.trdeg_of_isDomain] at ht
  norm_num at ht

lemma two_as_one_eval {A : Type} [CommRing A] [Algebra ℝ A] (u v : A) (q : Polys ℝ 2) :
    MvPolynomial.aeval ![u, v] q =
      (MvPolynomial.finSuccEquiv ℝ 1 q).eval₂ (MvPolynomial.aeval (fun _ : Fin 1 => v)).toRingHom u := by
  let f : (Polys ℝ 1)[X] →ₐ[ℝ] A :=
    Polynomial.eval₂AlgHom (MvPolynomial.aeval (fun _ : Fin 1 => v)) u (fun _ => Commute.all _ _)
  have h : MvPolynomial.aeval ![u, v] = f.comp (MvPolynomial.finSuccEquiv ℝ 1).toAlgHom := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
      change u = f ((MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.X 0))
      rw [MvPolynomial.finSuccEquiv_X_zero]
      exact (Polynomial.eval₂_X ..).symm
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
      change v = f ((MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.X ((0 : Fin 1).succ)))
      rw [MvPolynomial.finSuccEquiv_X_succ]
      change v = Polynomial.eval₂ _ u (Polynomial.C (MvPolynomial.X (0 : Fin 1)))
      simp
  exact DFunLike.congr_fun h q

lemma nonzero_relation_on_axis (u v : ℝ[X]) (hu : u ≠ 0) :
    ∃ Q : Polys ℝ 2,
      MvPolynomial.aeval (profile u v) Q = 0 ∧
      MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X] Q ≠ 0 := by
  obtain ⟨q, hq, he⟩ := profile_dependent u v
  let e := MvPolynomial.finSuccEquiv ℝ 1
  have hne : e q ≠ 0 := by exact fun h => hq (e.injective (h.trans (map_zero e).symm))
  obtain ⟨H, hf, hH⟩ := (e q).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne 0
  simp only [Polynomial.C_0, sub_zero] at hf hH
  let Q := e.symm H
  have hpoly : q = MvPolynomial.X 0 ^ (e q).rootMultiplicity 0 * Q := by
    apply e.injective
    rw [map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
    exact hf
  refine ⟨Q, ?_, ?_⟩
  · rw [hpoly, map_mul, map_pow, MvPolynomial.aeval_X, profile, Matrix.cons_val_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu)
  · rw [two_as_one_eval]
    change (e (e.symm H)).eval₂ _ (0 : ℝ[X]) ≠ 0
    rw [AlgEquiv.apply_symm_apply]
    rw [Polynomial.eval₂_at_zero]
    apply fun hz => hH ((Polynomial.X_dvd_iff).mpr ?_)
    exact one_eval_injective (hz.trans (map_zero _).symm)

lemma exceptional_projection {ρ b : ℝ[X]} {F D : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hd : MvPolynomial.aeval (profile ρ b) D ≠ 0) (i : Fin 2) :
    ∃ G : ℝ[X], G ≠ 0 ∧
      ∀ x : Fin 2 → ℝ, MvPolynomial.eval x F = 0 → MvPolynomial.eval x D = 0 →
        G.eval (x i) = 0 := by
  let H := MvPolynomial.aeval (profile ρ b) D
  let V := profile ρ b i
  obtain ⟨Q, hQ, hQ0⟩ := nonzero_relation_on_axis H V hd
  let A : Polys ℝ 2 →ₐ[ℝ] Polys ℝ 2 := MvPolynomial.aeval ![D, MvPolynomial.X i]
  have haz : MvPolynomial.aeval (profile ρ b) (A Q) = 0 := by
    rw [aeval_comp]
    have ht : (fun j => MvPolynomial.aeval (profile ρ b) (![D, MvPolynomial.X i] j)) =
        profile H V := by
      funext j
      fin_cases j
      · rfl
      · exact MvPolynomial.aeval_X _ _
    rw [ht]
    exact hQ
  have hdiv := (hF _).mp haz
  refine ⟨MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X] Q, hQ0, fun x hx hz => ?_⟩
  have hv : MvPolynomial.aeval x (A Q) = 0 :=
    zero_dvd_iff.mp (hx ▸ map_dvd (MvPolynomial.aeval x) hdiv)
  let e : ℝ[X] →ₐ[ℝ] ℝ := Polynomial.aeval (x i)
  change e (MvPolynomial.aeval ![(0 : ℝ[X]), Polynomial.X] Q) = 0
  rw [aeval_comp]
  rw [aeval_comp] at hv
  have ht : (fun j => e (![0, Polynomial.X] j)) =
      fun j => MvPolynomial.aeval x (![D, MvPolynomial.X i] j) := by
    funext j
    fin_cases j
    · change e 0 = MvPolynomial.aeval x D
      rw [map_zero]
      exact hz.symm
    · change Polynomial.aeval (x i) Polynomial.X = MvPolynomial.aeval x (MvPolynomial.X i)
      simp
  rw [ht]
  exact hv


lemma continuous_eval {n : ℕ} (q : Polys ℝ n) :
    Continuous (fun x : Fin n → ℝ => MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using (continuous_const : Continuous (fun _ : Fin n → ℝ => c))
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p j hp => simpa only [map_mul, MvPolynomial.eval_X, Pi.mul_def] using hp.mul (continuous_apply j)

lemma eval_coordinate_deriv {n : ℕ} (q : Polys ℝ n) (x : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (Function.update x j t) q)
      (MvPolynomial.eval x (MvPolynomial.pderiv j q)) (x j) := by
  have hself : Function.update x j (x j) = x := Function.update_eq_self j x
  induction q using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using hasDerivAt_const (x j) c
  | add p q hp hq =>
    simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hd : HasDerivAt (fun t => Function.update x j t i)
        (MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i))) (x j) := by
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self, MvPolynomial.pderiv_X_self, map_one, id_eq] using hasDerivAt_id' (x j)
      · simpa only [Function.update_of_ne hi, MvPolynomial.pderiv_X_of_ne hi, map_zero] using
          hasDerivAt_const (x j) (x i)
    simpa only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add, Pi.mul_def, hself]
      using hp.mul hd

lemma crossing_points {f : ℝ → ℝ} {a c δ : ℝ} (hd : HasDerivAt f c a) (hc : c ≠ 0)
    (hf : f a = 0) (hδ : 0 < δ) :
    ∃ l ∈ Ioo (a - δ) a, ∃ u ∈ Ioo a (a + δ), f l * c < 0 ∧ 0 < f u * c := by
  have hh (a' : ℝ) (hne : a' ≠ 0) :
      a' * (a'⁻¹ * (f (a + a') - f a) * c) = f (a + a') * c := by
    rw [hf, sub_zero]
    field_simp
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  have hleft := (hd.tendsto_slope_zero_left.mul_const c).eventually (Ioi_mem_nhds hcc)
  have hright := (hd.tendsto_slope_zero_right.mul_const c).eventually (Ioi_mem_nhds hcc)
  have hl' : ∀ᶠ y : ℝ in 𝓝[<] 0, -δ < y :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  have hu' : ∀ᶠ y : ℝ in 𝓝[>] 0, y < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  obtain ⟨v, hv, hvl, hvr⟩ := (hleft.and (hl'.and eventually_mem_nhdsWithin)).exists
  obtain ⟨w, hw, hwl, hwr⟩ := (hright.and (hu'.and eventually_mem_nhdsWithin)).exists
  have hvn : v < 0 := hvr
  have hwn : 0 < w := hwr
  change 0 < v⁻¹ • (f (a + v) - f a) * c at hv
  change 0 < w⁻¹ • (f (a + w) - f a) * c at hw
  simp only [smul_eq_mul] at hv hw
  refine ⟨a + v, ⟨by linarith, by linarith⟩, a + w, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [← hh v hvn.ne]
    exact mul_neg_of_neg_of_pos hvn hv
  · rw [← hh w hwn.ne']
    exact mul_pos hwn hw

lemma smooth_root_family {n : ℕ} (q : Polys ℝ n) (x : Fin n → ℝ) (i j : Fin n)
    (hx : MvPolynomial.eval x q = 0)
    (hd : MvPolynomial.eval x (MvPolynomial.pderiv i q) ≠ 0) :
    ∃ l u : ℝ, l < u ∧
      ∀ v ∈ Ioo l u, ∃ w : ℝ,
        MvPolynomial.eval (Function.update (Function.update x j v) i w) q = 0 := by
  let c := MvPolynomial.eval x (MvPolynomial.pderiv i q)
  have h := eval_coordinate_deriv q x i
  have h0 : MvPolynomial.eval (Function.update x i (x i)) q = 0 := by
    rwa [Function.update_eq_self]
  obtain ⟨L, hL, U, hU, hneg, hpos⟩ := crossing_points h hd h0 (by norm_num : (0 : ℝ) < 1)
  let g := fun (v w : ℝ) => MvPolynomial.eval (Function.update (Function.update x j v) i w) q * c
  have hl : g (x j) L < 0 := by simpa [g, Function.update_eq_self] using hneg
  have hu : 0 < g (x j) U := by simpa [g, Function.update_eq_self] using hpos
  have hg₁ (w : ℝ) : Continuous fun v => g v w :=
    ((continuous_eval q).comp ((continuous_const.update j continuous_id).update i continuous_const)).mul_const c
  have hg₂ (v : ℝ) : Continuous (g v) :=
    ((continuous_eval q).comp (continuous_const.update i continuous_id)).mul_const c
  have ht₁ := (hg₁ L).continuousAt.tendsto.eventually (Iio_mem_nhds hl)
  have ht₂ := (hg₁ U).continuousAt.tendsto.eventually (Ioi_mem_nhds hu)
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht₁.and ht₂)
  refine ⟨l, u, hl.trans hu, fun v hv => ?_⟩
  have hn : g v L < 0 := (hs hv).1
  have hp : 0 < g v U := (hs hv).2
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (hL.2.trans hU.1).le
    (hg₂ v).continuousOn (show 0 ∈ Icc (g v L) (g v U) from ⟨hn.le, hp.le⟩)
  exact ⟨w, (mul_eq_zero.mp hw).resolve_right hd⟩

lemma polynomial_not_zero_interval (G : ℝ[X]) (hG : G ≠ 0) {l u : ℝ} (hlu : l < u) :
    ∃ t ∈ Ioo l u, G.eval t ≠ 0 := by
  by_contra! h
  exact hG (Polynomial.eq_zero_of_infinite_isRoot G ((Ioo_infinite hlu).mono h))

lemma smooth_positive {ρ b : ℝ[X]} {F num D : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hρ : ρ ≠ 0)
    (hd : MvPolynomial.aeval (profile ρ b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile ρ b) num = Polynomial.X * MvPolynomial.aeval (profile ρ b) D)
    (hs : HasRealSurfacePoint (surfaceEquation F)) : ∃ t : ℝ, 0 < ρ.eval t := by
  let Δ : Polys ℝ 2 := MvPolynomial.X 0 * D
  have hΔ : MvPolynomial.aeval (profile ρ b) Δ ≠ 0 := by
    dsimp only [Δ]
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_ne_zero hρ hd
  obtain ⟨x, hx, i, hi⟩ := hs
  have hex : ∃ y : Fin 3 → ℝ, MvPolynomial.eval y (surfaceEquation F) = 0 ∧
      MvPolynomial.eval ![y 0 ^ 2 + y 1 ^ 2, y 2] Δ ≠ 0 := by
    by_cases hiz : i = 2
    · subst i
      obtain ⟨G, hG, hroot⟩ := exceptional_projection hF hΔ 0
      obtain ⟨l, u, hlu, hy⟩ := smooth_root_family _ x 2 0 hx hi
      let H := G.comp (Polynomial.X ^ 2 + Polynomial.C (x 1 ^ 2))
      have hH : H ≠ 0 := fun h => by
        rcases Polynomial.comp_eq_zero_iff.mp h with h0 | ⟨h0, _⟩
        · exact hG h0
        · have hc := congrArg (fun f : ℝ[X] => f.coeff 2) ‹_ = _›
          have hc₀ : (Polynomial.C (x 1 ^ 2)).coeff 2 = 0 := by simp only [Polynomial.coeff_C, if_neg (by decide : (2 : ℕ) ≠ 0)]
          rw [Polynomial.coeff_add, hc₀, add_zero] at hc
          norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
      obtain ⟨v, hv, h⟩ := polynomial_not_zero_interval H hH hlu
      obtain ⟨w, hw⟩ := hy v hv
      let y := Function.update (Function.update x 0 v) 2 w
      refine ⟨y, hw, fun hz => h ?_⟩
      have hnormal : MvPolynomial.eval ![y 0 ^ 2 + y 1 ^ 2, y 2] F = 0 :=
        (rotate_eval F y).symm.trans hw
      have hz' := hroot _ hnormal hz
      simpa [H, y, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)] using hz'
    · obtain ⟨G, hG, hroot⟩ := exceptional_projection hF hΔ 1
      obtain ⟨l, u, hlu, hy⟩ := smooth_root_family _ x i 2 hx hi
      obtain ⟨v, hv, h⟩ := polynomial_not_zero_interval G hG hlu
      obtain ⟨w, hw⟩ := hy v hv
      let y := Function.update (Function.update x 2 v) i w
      refine ⟨y, hw, fun hz => h ?_⟩
      have hnormal : MvPolynomial.eval ![y 0 ^ 2 + y 1 ^ 2, y 2] F = 0 :=
        (rotate_eval F y).symm.trans hw
      have hz' := hroot _ hnormal hz
      simpa [y, Function.update_of_ne (Ne.symm hiz)] using hz'
  obtain ⟨y, hy, hδ⟩ := hex
  let w : Fin 2 → ℝ := ![y 0 ^ 2 + y 1 ^ 2, y 2]
  have hw : MvPolynomial.aeval w F = 0 := (rotate_eval F y).symm.trans hy
  change MvPolynomial.aeval w Δ ≠ 0 at hδ
  unfold Δ at hδ
  rw [map_mul, MvPolynomial.aeval_X] at hδ
  have hh := eval_normalization hF hd hn w hw (right_ne_zero_of_mul hδ)
  refine ⟨MvPolynomial.aeval w num / MvPolynomial.aeval w D, ?_⟩
  change 0 < Polynomial.aeval _ ρ
  rw [hh.1]
  have hw0 : 0 ≤ w 0 := by dsimp [w]; positivity
  exact lt_of_le_of_ne hw0 (left_ne_zero_of_mul hδ).symm


lemma support_weight_succ {m : ℕ} (c : Fin m →₀ ℕ) (i : Fin m) :
    (c + Finsupp.single i 1).sum (fun _ e => e) = c.sum (fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index', Finsupp.sum_single_index]
  · rfl
  · intros; rfl
  · intros; rfl

lemma derivative_not_dvd {m : ℕ} (q : Polys ℝ m) (hq : 0 < q.totalDegree) :
    ∃ i : Fin m, ¬ q ∣ MvPolynomial.pderiv i q := by
  classical
  have hs : ∃ d ∈ q.support, d ≠ 0 := by
    by_contra! h
    have h0 : q.totalDegree = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd => by simp [h d hd])
    exact hq.ne' h0
  obtain ⟨d, hds, hd⟩ := hs
  have hi : ∃ i : Fin m, d i ≠ 0 := by
    by_contra! h
    exact hd (Finsupp.ext (by simpa using h))
  obtain ⟨i, hi⟩ := hi
  let k := d - Finsupp.single i 1
  have hk : k + Finsupp.single i 1 = d := Finsupp.sub_add_single_one_cancel hi
  have hder : MvPolynomial.pderiv i q ≠ 0 := by
    intro h
    have hc := congrArg (MvPolynomial.coeff k) h
    rw [MvPolynomial.coeff_pderiv, hk, MvPolynomial.coeff_zero] at hc
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hds) (by positivity) hc
  refine ⟨i, ?_⟩
  rintro ⟨r, hr⟩
  have hlt : (MvPolynomial.pderiv i q).totalDegree ≤ q.totalDegree - 1 := by
    apply Finset.sup_le
    intro c hc
    have hcs : c + Finsupp.single i 1 ∈ q.support := by
      apply MvPolynomial.mem_support_iff.mpr
      intro hz
      have hne := MvPolynomial.mem_support_iff.mp hc
      rw [MvPolynomial.coeff_pderiv, hz, zero_mul] at hne
      contradiction
    have ht := MvPolynomial.le_totalDegree hcs
    rw [support_weight_succ] at ht
    omega
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hr0 : r ≠ 0 := fun h => hder (by rw [hr, h, mul_zero])
  have hge : q.totalDegree ≤ (MvPolynomial.pderiv i q).totalDegree := by
    rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hq0 hr0]
    omega
  omega

lemma real_point_from_param {ρ b : ℝ[X]} {F : Polys ℝ 2} {P : Fin 3 → Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hP : Parametrizes (surfaceEquation F) P) :
    HasRealSurfacePoint (surfaceEquation F) := by
  let S := surfaceEquation F
  have hF0 := profile_nonzero hF
  have hS0 : S ≠ 0 := by
    intro h
    let e := AlgHom.id ℝ (Polys ℝ 2)
    have he : MvPolynomial.aeval (atRadius e) (rotate ℝ F) = AdjoinRoot.of _ (e F) :=
      atRadius_eval_rotate e F
    change rotate ℝ F = 0 at h
    rw [h, map_zero] at he
    exact hF0 ((of_quadratic_injective (e (MvPolynomial.X 0))) (he.symm.trans (map_zero _).symm))
  have hS : MvPolynomial.aeval P S = 0 := (hP _).mpr (dvd_refl _)
  have hd : 0 < S.totalDegree := by
    by_contra! hd
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
    rw [hc, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hS
    have hz : MvPolynomial.coeff 0 S = 0 :=
      (MvPolynomial.C_injective (Fin 2) ℝ) (hS.trans (map_zero MvPolynomial.C).symm)
    exact hS0 (by rw [hc, hz, map_zero])
  obtain ⟨i, hi⟩ := derivative_not_dvd S hd
  have hne : MvPolynomial.aeval P (MvPolynomial.pderiv i S) ≠ 0 :=
    fun h => hi ((hP _).mp h)
  have hnonzero (q : Polys ℝ 2) (hq : q ≠ 0) : ∃ x : Fin 2 → ℝ, MvPolynomial.eval x q ≠ 0 := by
    by_contra! h
    exact hq (MvPolynomial.funext (by simpa using h))
  obtain ⟨y, hy⟩ := hnonzero _ hne
  let x : Fin 3 → ℝ := fun j => MvPolynomial.eval y (P j)
  let evalY : Polys ℝ 2 →ₐ[ℝ] ℝ := MvPolynomial.aeval y
  refine ⟨x, ?_, i, ?_⟩
  · change MvPolynomial.aeval (fun j => evalY (P j)) S = 0
    rw [← aeval_comp evalY, hS, map_zero]
  · change MvPolynomial.aeval (fun j => evalY (P j)) (MvPolynomial.pderiv i S) ≠ 0
    rwa [← aeval_comp evalY]

lemma eval_tube {ρ b : ℝ[X]} {P : Fin 3 → Polys ℝ 2} {T : Polys ℝ 2}
    (hρ : Polynomial.aeval T ρ = P 0 ^ 2 + P 1 ^ 2) (hb : Polynomial.aeval T b = P 2)
    (x : Fin 2 → ℝ) :
    ρ.eval (MvPolynomial.eval x T) = MvPolynomial.eval x (P 0) ^ 2 + MvPolynomial.eval x (P 1) ^ 2 ∧
      b.eval (MvPolynomial.eval x T) = MvPolynomial.eval x (P 2) := by
  let e : Polys ℝ 2 →ₐ[ℝ] ℝ := MvPolynomial.aeval x
  change Polynomial.aeval (e T) ρ = e (P 0) ^ 2 + e (P 1) ^ 2 ∧
    Polynomial.aeval (e T) b = e (P 2)
  simp only [Polynomial.aeval_algHom_apply, hρ, hb, map_add, map_pow, and_self]

lemma hits_positive_interval {p a b : ℝ[X]} {F D num : Polys ℝ 2}
    {P : Fin 3 → Polys ℝ 2} {T : Polys ℝ 2}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile (p * a ^ 2) b) q = 0 ↔ F ∣ q)
    (hN : MvPolynomial.aeval (profile (p * a ^ 2) b) num =
      Polynomial.X * MvPolynomial.aeval (profile (p * a ^ 2) b) D)
    (ha : a ≠ 0) (hP : ProperParametrizes (surfaceEquation F) P)
    (hD : MvPolynomial.aeval P (rotate ℝ D) ≠ 0)
    (hT : MvPolynomial.aeval P (rotate ℝ num) = T * MvPolynomial.aeval P (rotate ℝ D))
    {l u : ℝ} (hlu : l < u) (hpos : ∀ t ∈ Ioo l u, 0 < p.eval t) :
    ∃ x : Fin 2 → ℝ, MvPolynomial.eval x T ∈ Ioo l u := by
  obtain ⟨E, hE, hreal⟩ := proper_realize hP
  let A := {t ∈ Ioo l u | a.eval t ≠ 0}
  have hA : A.Infinite := (Ioo_infinite hlu).sdiff (a.finite_setOfPred_isRoot ha)
  by_contra! hbad
  have hdvd : rotate ℝ F ∣ E * rotate ℝ D := by
    apply positive_branch_density hF _ hA
    · intro t ht
      change t ∈ Ioo l u ∧ a.eval t ≠ 0 at ht
      rw [Polynomial.eval_mul, Polynomial.eval_pow]
      exact mul_pos (hpos t ht.1) (sq_pos_of_ne_zero ht.2)
    · intro t ht x y hxy
      let v : Fin 3 → ℝ := ![x, y, b.eval t]
      have hv := normal_point ((hF F).mpr (dvd_refl F)) hxy
      change MvPolynomial.aeval v (E * rotate ℝ D) = 0
      rw [map_mul, mul_eq_zero]
      by_contra! hne
      obtain ⟨w, hw⟩ := hreal v hv hne.1
      let e : Polys ℝ 2 →ₐ[ℝ] ℝ := MvPolynomial.aeval w
      have hv_eq : (fun i => e (P i)) = v := funext (hw)
      have hiden := congrArg e hT
      simp only [aeval_comp, hv_eq, map_mul] at hiden
      have heval (q : Polys ℝ 2) : MvPolynomial.aeval v (rotate ℝ q) =
          (MvPolynomial.aeval (profile (p * a ^ 2) b) q).eval t := by
        rw [rotate_eval, ← eval_profileAt]
        change MvPolynomial.aeval ![x ^ 2 + y ^ 2, b.eval t] q =
          MvPolynomial.aeval ![(p * a ^ 2).eval t, b.eval t] q
        rw [hxy]
      have htn : MvPolynomial.aeval v (rotate ℝ num) = t * MvPolynomial.aeval v (rotate ℝ D) := by
        rw [heval, heval, hN, Polynomial.eval_mul, Polynomial.eval_X]
      exact hbad w (by
        change e T ∈ Ioo l u
        rw [mul_right_cancel₀ hne.2 (hiden.symm.trans htn)]
        exact ht.1)
  have hzero := (hP.1 (E * rotate ℝ D)).mpr hdvd
  rw [map_mul] at hzero
  exact mul_ne_zero hE hD hzero

lemma polynomial_constant_of_bounded {n : ℕ} (T : Polys ℝ n) {C : ℝ}
    (hC : ∀ x : Fin n → ℝ, |MvPolynomial.eval x T| ≤ C) :
    ∀ x y : Fin n → ℝ, MvPolynomial.eval x T = MvPolynomial.eval y T := by
  intro x y
  let L : Fin n → ℝ[X] := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)
  let f := MvPolynomial.aeval L T
  have he (t : ℝ) : f.eval t = MvPolynomial.eval (fun i => x i + t * (y i - x i)) T := by
    let e : ℝ[X] →ₐ[ℝ] ℝ := Polynomial.aeval t
    have h := aeval_comp e L T
    change f.eval t = _
    change f.eval t = _ at h
    change f.eval t = MvPolynomial.aeval (fun i => x i + t * (y i - x i)) T
    simpa only [L, e, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply] using h
  have hle : f.degree ≤ 0 := by
    by_contra! hp
    have hh := (f.abs_tendsto_atTop hp).eventually (Filter.eventually_gt_atTop C)
    obtain ⟨t, ht⟩ := hh.exists
    exact (not_lt_of_ge (he t ▸ hC _ : |f.eval t| ≤ C)) ht
  have hnd : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hnd
  have hx := he 0
  have hy := he 1
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hx hy
  rw [← hx, ← hy, ← hc]
  simp

lemma simple_root_derivative {p : ℝ[X]} (hp : Squarefree p) {r : ℝ} (hr : p.eval r = 0) :
    p.derivative.eval r ≠ 0 := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hq0 : q.eval r ≠ 0 := by
    intro hz
    obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hdiv : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C r) ∣ p :=
      ⟨w, by rw [hq, hw, mul_assoc]⟩
    exact Polynomial.not_isUnit_X_sub_C r (hp _ hdiv)
  rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
  simpa using hq0


lemma negative_away_from_roots (p a : ℝ[X]) (ha : a ≠ 0) {l u r : ℝ}
    (hr : r ∈ Ioo l u) (hpr : p.eval r < 0) :
    ∃ s ∈ Ioo l u, p.eval s < 0 ∧ a.eval s ≠ 0 := by
  have hopen : IsOpen (Ioo l u ∩ {t | p.eval t < 0}) :=
    isOpen_Ioo.inter (isOpen_lt p.continuous continuous_const)
  obtain ⟨L, U, hlu, hsub⟩ := hopen.exists_Ioo_subset ⟨r, hr, hpr⟩
  obtain ⟨s, hs, hsa⟩ := polynomial_not_zero_interval a ha hlu
  exact ⟨s, (hsub hs).1, (hsub hs).2, hsa⟩

lemma reach_positive_point {p : ℝ[X]} {T : Polys ℝ 2}
    (reach : ∀ l u : ℝ, l < u → (∀ t ∈ Ioo l u, 0 < p.eval t) →
      ∃ x : Fin 2 → ℝ, MvPolynomial.eval x T ∈ Ioo l u)
    {l u r : ℝ} (hr : r ∈ Ioo l u) (hpr : 0 < p.eval r) :
    ∃ x : Fin 2 → ℝ, MvPolynomial.eval x T ∈ Ioo l u := by
  have hopen : IsOpen (Ioo l u ∩ {t | 0 < p.eval t}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const p.continuous)
  obtain ⟨L, U, hlu, hsub⟩ := hopen.exists_Ioo_subset ⟨r, hr, hpr⟩
  obtain ⟨x, hx⟩ := reach L U hlu (fun z hz => (hsub hz).2)
  exact ⟨x, (hsub hx).1⟩

lemma straddle_root {p a : ℝ[X]} {T : Polys ℝ 2}
    (hp : Squarefree p) (ha : a ≠ 0)
    (reach : ∀ l u : ℝ, l < u → (∀ t ∈ Ioo l u, 0 < p.eval t) →
      ∃ x : Fin 2 → ℝ, MvPolynomial.eval x T ∈ Ioo l u)
    {r δ : ℝ} (hδ : 0 < δ) (hr : p.eval r = 0) :
    ∃ w : ℝ, ∃ x : Fin 2 → ℝ, p.eval w < 0 ∧ a.eval w ≠ 0 ∧
      ((w ∈ Ioo (r - δ) r ∧ MvPolynomial.eval x T ∈ Ioo r (r + δ)) ∨
        (w ∈ Ioo r (r + δ) ∧ MvPolynomial.eval x T ∈ Ioo (r - δ) r)) := by
  let c := p.derivative.eval r
  have hc : c ≠ 0 := simple_root_derivative hp hr
  obtain ⟨l, hl, u, hu, hneg, hpos⟩ := crossing_points (p.hasDerivAt r) hc hr hδ
  rcases lt_or_gt_of_ne hc with hcn | hcp
  · have hpl : 0 < p.eval l := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hh hcn.le)) hneg
    have hpu : p.eval u < 0 := by
      by_contra! hz
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hz hcn.le)) hpos
    obtain ⟨w, hw, hwp, hwa⟩ := negative_away_from_roots p a ha hu hpu
    obtain ⟨x, hx⟩ := reach_positive_point reach hl hpl
    exact ⟨w, x, hwp, hwa, Or.inr ⟨hw, hx⟩⟩
  · have hpl : p.eval l < 0 :=
      (mul_lt_mul_iff_right₀ hcp).mp (by simpa only [mul_zero, zero_mul, mul_comm c, c] using hneg)
    have hpu : 0 < p.eval u :=
      (mul_lt_mul_iff_right₀ hcp).mp (by simpa only [mul_zero, zero_mul, mul_comm c, c] using hpos)
    obtain ⟨w, hw, hwp, hwa⟩ := negative_away_from_roots p a ha hl hpl
    obtain ⟨x, hx⟩ := reach_positive_point reach hu hpu
    exact ⟨w, x, hwp, hwa, Or.inl ⟨hw, hx⟩⟩

lemma at_most_one_root {p a : ℝ[X]} {P : Fin 3 → Polys ℝ 2} {T : Polys ℝ 2}
    (hp : Squarefree p) (ha : a ≠ 0)
    (hρ : Polynomial.aeval T (p * a ^ 2) = P 0 ^ 2 + P 1 ^ 2)
    (reach : ∀ l u : ℝ, l < u → (∀ t ∈ Ioo l u, 0 < p.eval t) →
      ∃ x : Fin 2 → ℝ, MvPolynomial.eval x T ∈ Ioo l u) :
    ∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r = s := by
  let f : (Fin 2 → ℝ) → ℝ := fun x => MvPolynomial.eval x T
  have hR : OrdConnected (range f) := by
    apply IsPreconnected.ordConnected
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (continuous_eval T).continuousOn
  have hbad {w : ℝ} (hwp : p.eval w < 0) (hwa : a.eval w ≠ 0) : w ∉ range f := by
    rintro ⟨x, rfl⟩
    let e : Polys ℝ 2 →ₐ[ℝ] ℝ := MvPolynomial.aeval x
    have h := congrArg e hρ
    rw [← Polynomial.aeval_algHom_apply, map_add, map_pow, map_pow] at h
    change (p * a ^ 2).eval (f x) = MvPolynomial.eval x (P 0) ^ 2 + MvPolynomial.eval x (P 1) ^ 2 at h
    rw [Polynomial.eval_mul, Polynomial.eval_pow] at h
    have hn := mul_neg_of_neg_of_pos hwp (sq_pos_of_ne_zero hwa)
    nlinarith only [h, hn, sq_nonneg (MvPolynomial.eval x (P 0)), sq_nonneg (MvPolynomial.eval x (P 1))]
  suffices h : ∀ r s : ℝ, r < s → p.eval r = 0 → p.eval s = 0 → False by
    intro r s hr hs
    rcases lt_trichotomy r s with hlt | he | hgt
    · exact (h r s hlt hr hs).elim
    · exact he
    · exact (h s r hgt hs hr).elim
  intro r s hrs hr hs
  let δ := (s - r) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsep : r + δ < s - δ := by dsimp [δ]; linarith
  obtain ⟨w, x, hwp, hwa, hcase⟩ := straddle_root hp ha reach hδ hr
  obtain ⟨z, y, hzp, hza, hcase'⟩ := straddle_root hp ha reach hδ hs
  have hw := hbad hwp hwa
  have hz := hbad hzp hza
  have hxrange : f x ∈ range f := mem_range_self _
  have hyrange : f y ∈ range f := mem_range_self _
  have hleft : w ∈ Ioo (r - δ) r ∧ f x ∈ Ioo r (r + δ) := by
    rcases hcase with h | h
    · exact h
    · have hy : s - δ < f y := by
        rcases hcase' with h' | h'
        · exact (sub_lt_self s hδ).trans h'.2.1
        · exact h'.2.1
      exact (hw (hR.out hxrange hyrange
        ⟨(h.2.2.trans h.1.1).le, (h.1.2.trans (hsep.trans hy)).le⟩)).elim
  have hright : z ∈ Ioo s (s + δ) ∧ f y ∈ Ioo (s - δ) s := by
    rcases hcase' with h | h
    · exact (hz (hR.out hxrange hyrange
        ⟨(hleft.2.2.trans (hsep.trans h.1.1)).le, (h.1.2.trans h.2.1).le⟩)).elim
    · exact h
  have hxy : f x < f y := hleft.2.2.trans (hsep.trans hright.2.1)
  have hxb : w < f x := hleft.1.2.trans hleft.2.1
  have hyb : f y < z := hright.2.2.trans hright.1.1
  have hbounded (v : Fin 2 → ℝ) : |f v| ≤ max |w| |z| := by
    have hv : f v ∈ range f := mem_range_self _
    have hllo : w < f v := by
      by_contra! hle
      exact hw (hR.out hv hxrange ⟨hle, hxb.le⟩)
    have httu : f v < z := by
      by_contra! hle
      exact hz (hR.out hyrange hv ⟨hyb.le, hle⟩)
    apply abs_le.mpr
    exact ⟨by linarith [neg_abs_le w, le_max_left |w| |z|],
      by linarith [le_abs_self z, le_max_right |w| |z|]⟩
  exact hxy.ne (polynomial_constant_of_bounded T hbounded x y)


noncomputable def shiftedQuadratic (r v : ℝ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C r) ^ 2 + Polynomial.C (v ^ 2)

lemma shiftedQuadratic_degree (r v : ℝ) : (shiftedQuadratic r v).natDegree = 2 := by
  have hx : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C _
  unfold shiftedQuadratic
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, hx]; decide),
    Polynomial.natDegree_pow, hx]

lemma shiftedQuadratic_pos (r : ℝ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    0 < (shiftedQuadratic r v).eval t := by
  simp only [shiftedQuadratic, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  positivity

lemma quadratic_factor (p : ℝ[X]) (hp : 0 < p.natDegree) (hn : ∀ t : ℝ, p.eval t ≠ 0) :
    ∃ r v : ℝ, 0 < v ∧ ∃ q : ℝ[X], p = shiftedQuadratic r v * q := by
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp
  obtain ⟨g, hg, q, h⟩ :=
    WfDvdMonoid.exists_irreducible_factor (fun h => hdeg.ne' (Polynomial.degree_eq_zero_of_isUnit h))
      (fun h => by simp [h] at hp)
  have hnG (t : ℝ) : g.eval t ≠ 0 := by
    intro hz
    exact hn t (by rw [h, Polynomial.eval_mul, hz, zero_mul])
  have hpos : 0 < g.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg)
  have h₂ : g.natDegree = 2 := by
    have hle := hg.natDegree_le_two
    by_contra! hne
    have heq : g.natDegree = 1 := by omega
    have hd : g.degree = 1 := by rw [Polynomial.degree_eq_natDegree hg.ne_zero, heq]; rfl
    obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one hd
    exact hnG x hx
  let c := g.leadingCoeff
  let r := -g.coeff 1 / (2 * c)
  let Δ := g.coeff 0 / c - r ^ 2
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero
  have hexp (x : ℝ) : g.eval x = c * ((x - r) ^ 2 + Δ) := by
    rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega : g.natDegree < 3)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    have hlead : g.coeff 2 = c := by rw [← h₂]; rfl
    rw [hlead]
    unfold Δ r c
    field_simp [show g.leadingCoeff ≠ 0 from hc]
    <;> ring
  have hΔ : 0 < Δ := by
    by_contra! he
    apply hnG (r + Real.sqrt (-Δ))
    rw [hexp, add_sub_cancel_left, Real.sq_sqrt (by linarith), neg_add_cancel, mul_zero]
  let v := Real.sqrt Δ
  have hv : 0 < v := Real.sqrt_pos.mpr hΔ
  have hv2 : v ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hgq : g = Polynomial.C c * shiftedQuadratic r v := by
    apply Polynomial.funext
    intro x
    simp only [hexp, shiftedQuadratic, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add, hv2]
  refine ⟨r, v, hv, Polynomial.C c * q, ?_⟩
  rw [h, hgq]
  ring

lemma norm_pair {A : Type} [CommRing A] (x y c d : A) :
    (c * x - d * y) ^ 2 + (d * x + c * y) ^ 2 =
      (c ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2) := by ring

lemma rootless_norm (p : ℝ[X]) (hn : ∀ t : ℝ, p.eval t ≠ 0) :
    ∃ ε : ℝ, ∃ g h : ℝ[X], (ε = 1 ∨ ε = -1) ∧
      p = Polynomial.C ε * (g ^ 2 + h ^ 2) ∧ ∀ t : ℝ, 0 < g.eval t ^ 2 + h.eval t ^ 2 := by
  generalize hdeg : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hzero : n = 0
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (hdeg.trans hzero)
      have hc0 : c ≠ 0 := by
        intro hz
        exact hn 0 (by rw [← hc, hz, Polynomial.eval_C])
      have hpos : 0 < |c| := abs_pos.mpr hc0
      have hsq := Real.sq_sqrt hpos.le
      let ε : ℝ := if 0 < c then 1 else -1
      have he : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
      have heq : ε * |c| = c := by
        dsimp [ε]
        split_ifs with h
        · rw [abs_of_pos h, one_mul]
        · rw [abs_of_nonpos (le_of_not_gt h), neg_one_mul, neg_neg]
      refine ⟨ε, Polynomial.C (Real.sqrt |c|), 0, he, ?_, fun t => ?_⟩
      · rw [← hc, zero_pow (by decide), add_zero, ← map_pow, hsq, ← map_mul, heq]
      · simpa only [Polynomial.eval_C, Polynomial.eval_zero, zero_pow (by decide : 2 ≠ 0), add_zero, hsq]
          using hpos
    · have hpos : 0 < p.natDegree := by omega
      obtain ⟨r, v, hv, q, hp⟩ := quadratic_factor p hpos hn
      have hnq (x : ℝ) : q.eval x ≠ 0 := by
        intro hz
        exact hn x (by rw [hp, Polynomial.eval_mul, hz, mul_zero])
      have hlt : q.natDegree < n := by
        rw [← hdeg, hp, Polynomial.natDegree_mul, shiftedQuadratic_degree]
        · omega
        · exact fun hz => (shiftedQuadratic_pos r hv 0).ne' (by rw [hz, Polynomial.eval_zero])
        · exact fun h => hnq 0 (by simp [h])
      obtain ⟨ε, g, h, hε, hq, _⟩ := ih q.natDegree hlt q hnq rfl
      let X := Polynomial.X - Polynomial.C r
      let Y := Polynomial.C v
      refine ⟨ε, X * g - Y * h, Y * g + X * h, hε, ?_, ?_⟩
      · rw [norm_pair, hp, hq]
        have hXY : shiftedQuadratic r v = X ^ 2 + Y ^ 2 := by
          dsimp [X, Y, shiftedQuadratic]
          rw [map_pow]
        rw [hXY]
        ring
      · intro t
        rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_mul, norm_pair]
        have hX : 0 < X.eval t ^ 2 + Y.eval t ^ 2 := by
          dsimp [Y]
          rw [Polynomial.eval_C]
          positivity
        have hG : 0 < g.eval t ^ 2 + h.eval t ^ 2 := by
          have hn' := hnq t
          rw [hq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_pow] at hn'
          exact lt_of_le_of_ne (by positivity) (right_ne_zero_of_mul hn').symm
        exact mul_pos hX hG

lemma root_split {p : ℝ[X]} (hp : Squarefree p) {r : ℝ} (hr : p.eval r = 0)
    (hu : ∀ t : ℝ, p.eval t = 0 → t = r) :
    ∃ q : ℝ[X], p = (Polynomial.X - Polynomial.C r) * q ∧ ∀ t : ℝ, q.eval t ≠ 0 := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  refine ⟨q, hq, fun t ht => ?_⟩
  have ht' : p.eval t = 0 := by rw [hq, Polynomial.eval_mul, ht, mul_zero]
  have htr := hu t ht'
  subst t
  have hder := simple_root_derivative hp hr
  rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C] at hder
  exact hder (by simp [ht])


abbrev ParamRing := Polys ℝ 2
abbrev ParamField := FractionRing ParamRing

noncomputable def intoFrac : ParamRing →ₐ[ℝ] ParamField :=
  IsScalarTower.toAlgHom ℝ ParamRing ParamField

lemma frac_inj : Function.Injective intoFrac := IsFractionRing.injective _ _

noncomputable def coordinateField (P : Fin 3 → ParamRing) : IntermediateField ℝ ParamField :=
  IntermediateField.adjoin ℝ (range (fun i => intoFrac (P i)))

lemma field_contains_coord (P : Fin 3 → ParamRing) (i : Fin 3) :
    intoFrac (P i) ∈ coordinateField P :=
  IntermediateField.mem_adjoin_of_mem ℝ (show intoFrac (P i) ∈ range (fun j => intoFrac (P j)) from ⟨i, rfl⟩)

lemma field_contains_eval (K : IntermediateField ℝ ParamField) {x : ParamField} (hx : x ∈ K)
    (q : ℝ[X]) : Polynomial.aeval x q ∈ K :=
  (Algebra.adjoin_le (S := K.toSubalgebra) (s := {x}) (by simpa using hx))
    (Polynomial.aeval_mem_adjoin_singleton ℝ x)

lemma param_from_coordinateField {S : Polys ℝ 3} {P : Fin 3 → ParamRing}
    (hP : Parametrizes S P) (hgen : ∀ i : Fin 2, intoFrac (MvPolynomial.X i) ∈ coordinateField P) :
    ProperParametrizes S P := by
  refine ⟨hP, fun i => ?_⟩
  obtain ⟨num, den, h⟩ := (IntermediateField.mem_adjoin_range_iff ℝ _ _).mp (hgen i)
  rw [← aeval_comp intoFrac, ← aeval_comp intoFrac] at h
  have hX : intoFrac (MvPolynomial.X i) ≠ 0 := fun hz =>
    MvPolynomial.X_ne_zero (R := ℝ) i (frac_inj (hz.trans (map_zero intoFrac).symm))
  have hden : intoFrac (MvPolynomial.aeval P den) ≠ 0 := by
    intro hz
    rw [hz, div_zero] at h
    exact hX h
  refine ⟨num, den, fun hz => hden (by rw [hz, map_zero]), ?_⟩
  apply frac_inj
  rw [map_mul, h, div_mul_cancel₀ _ hden]

lemma parameter_in_field {ρ b : ℝ[X]} {F num D : Polys ℝ 2} {P : Fin 3 → ParamRing} {T : ParamRing}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hP : Parametrizes (surfaceEquation F) P)
    (hd : MvPolynomial.aeval (profile ρ b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile ρ b) num = Polynomial.X * MvPolynomial.aeval (profile ρ b) D)
    (hr : Polynomial.aeval T ρ = P 0 ^ 2 + P 1 ^ 2) (hb : Polynomial.aeval T b = P 2) :
    intoFrac T ∈ coordinateField P := by
  let e : ℝ[X] →ₐ[ℝ] ParamRing := Polynomial.aeval T
  have hval (q : Polys ℝ 2) : e (MvPolynomial.aeval (profile ρ b) q) =
      MvPolynomial.aeval P (rotate ℝ q) := by
    rw [aeval_comp, rotate_eval]
    have htuple : (fun i => e (profile ρ b i)) = ![P 0 ^ 2 + P 1 ^ 2, P 2] := by
      funext i
      fin_cases i
      · exact hr
      · exact hb
    rw [htuple]
  have hd' : MvPolynomial.aeval P (rotate ℝ D) ≠ 0 := fun hz => hd
    (rotate_dvd (MvPolynomial.aeval (profile ρ b)) ((hF F).mpr (dvd_refl _)) ((hP _).mp hz))
  have ht := congrArg e hn
  rw [hval, map_mul, hval] at ht
  have hT : e Polynomial.X = T := Polynomial.aeval_X T
  rw [hT] at ht
  apply (IntermediateField.mem_adjoin_range_iff ℝ _ _).mpr
  refine ⟨rotate ℝ num, rotate ℝ D, ?_⟩
  rw [← aeval_comp intoFrac, ← aeval_comp intoFrac, ht, map_mul,
    mul_div_cancel_right₀ _ (fun hz => hd' (frac_inj (hz.trans (map_zero intoFrac).symm)))]

def coversCircle (T X Y : ParamRing) (ρ : ℝ[X]) (t : ℝ) : Prop :=
  ∃ E : Finset (ℝ × ℝ), ∀ x y : ℝ, x ^ 2 + y ^ 2 = ρ.eval t → (x, y) ∉ E →
    ∃ v : Fin 2 → ℝ, MvPolynomial.eval v T = t ∧
      MvPolynomial.eval v X = x ∧ MvPolynomial.eval v Y = y

lemma circle_cross_section {r y : ℝ} (hr : 0 < r) (hy : y ∈ Ioo (-(Real.sqrt r)) (Real.sqrt r)) :
    ∃ x : ℝ, 0 < x ∧ x ^ 2 + y ^ 2 = r := by
  have hsq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.le
  have hylt : y ^ 2 < r := by
    have h := mul_pos (sub_pos.mpr hy.2) (show 0 < Real.sqrt r + y by linarith [hy.1])
    nlinarith
  exact ⟨Real.sqrt (r - y ^ 2), Real.sqrt_pos.mpr (sub_pos.mpr hylt),
    by rw [Real.sq_sqrt (by linarith)]; ring⟩

lemma infinite_available_heights {r : ℝ} (hr : 0 < r) (E : Finset (ℝ × ℝ)) :
    (Ioo (-(Real.sqrt r)) (Real.sqrt r) \ (↑(E.image Prod.snd) : Set ℝ)).Infinite := by
  classical
  exact (Ioo_infinite (by linarith [Real.sqrt_pos.mpr hr])).sdiff (Finset.finite_toSet _)

lemma covers_reaches {T X Y : ParamRing} {ρ : ℝ[X]} {t : ℝ}
    (hp : 0 < ρ.eval t) (hcover : coversCircle T X Y ρ t) :
    ∃ v : Fin 2 → ℝ, MvPolynomial.eval v T = t := by
  classical
  obtain ⟨E, hE⟩ := hcover
  obtain ⟨y, hy, hyE⟩ := (infinite_available_heights hp E).nonempty
  obtain ⟨x, _, hxy⟩ := circle_cross_section hp hy
  obtain ⟨v, hv, _, _⟩ := hE x y hxy (fun hc => hyE (Finset.mem_image_of_mem Prod.snd hc))
  exact ⟨v, hv⟩

noncomputable def coordinates (T X Y : ParamRing) (b : ℝ[X]) : Fin 3 → ParamRing :=
  ![X, Y, Polynomial.aeval T b]

lemma param_of_circles {ρ b : ℝ[X]} {F : Polys ℝ 2} {T X Y : ParamRing}
    (hF : ∀ q : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) q = 0 ↔ F ∣ q)
    (hr : X ^ 2 + Y ^ 2 = Polynomial.aeval T ρ) (hpos : ∃ t : ℝ, 0 < ρ.eval t)
    (hc : ∀ t : ℝ, 0 < ρ.eval t → coversCircle T X Y ρ t) :
    Parametrizes (surfaceEquation F) (coordinates T X Y b) := by
  classical
  let P := coordinates T X Y b
  have hP : MvPolynomial.aeval P (surfaceEquation F) = 0 := by
    change MvPolynomial.aeval P (rotate ℝ F) = 0
    rw [rotate_eval]
    change MvPolynomial.aeval ![X ^ 2 + Y ^ 2, Polynomial.aeval T b] F = 0
    rw [hr]
    let a : ℝ[X] →ₐ[ℝ] ParamRing := Polynomial.aeval T
    have h : ![Polynomial.aeval T ρ, Polynomial.aeval T b] =
        fun i => a (profile ρ b i) := by
      funext i
      fin_cases i <;> rfl
    rw [h, ← aeval_comp, (hF F).mpr (dvd_refl _), map_zero]
  intro q
  refine ⟨fun hz => ?_, fun hd => zero_dvd_iff.mp (hP ▸ map_dvd (MvPolynomial.aeval P) hd)⟩
  let A := {t : ℝ | 0 < ρ.eval t}
  have hA : A.Infinite := by
    have ho : IsOpen A := isOpen_lt continuous_const ρ.continuous
    obtain ⟨l, u, hlu, hsub⟩ := ho.exists_Ioo_subset hpos
    exact (Ioo_infinite hlu).mono hsub
  apply density hF q A hA
  intro t ht
  obtain ⟨E, hE⟩ := hc t ht
  apply (infinite_available_heights ht E).mono
  intro y hy
  obtain ⟨x, hx, hxy⟩ := circle_cross_section ht hy.1
  have hv (z : ℝ) (hz' : z ^ 2 + y ^ 2 = ρ.eval t) :
      MvPolynomial.eval ![z, y, b.eval t] q = 0 := by
    obtain ⟨v, hv, hxv, hyv⟩ := hE z y hz' (fun hye => hy.2 (Finset.mem_image_of_mem Prod.snd hye))
    let e : ParamRing →ₐ[ℝ] ℝ := MvPolynomial.aeval v
    have htuple : (fun i => e (P i)) = ![z, y, b.eval t] := by
      funext i
      fin_cases i
      · exact hxv
      · exact hyv
      · change e (Polynomial.aeval T b) = Polynomial.aeval t b
        rw [← Polynomial.aeval_algHom_apply, show e T = t from hv]
    change MvPolynomial.aeval ![z, y, b.eval t] q = 0
    rw [← htuple, ← aeval_comp, hz, map_zero]
  exact ⟨x, hx.ne', hxy, hv x hxy, hv (-x) (by simpa only [neg_sq] using hxy)⟩

structure TubeModel (q : ℝ[X]) where
  t : ParamRing
  x : ParamRing
  y : ParamRing
  radial : x ^ 2 + y ^ 2 = Polynomial.aeval t q
  coverage : ∀ r : ℝ, 0 < q.eval r → coversCircle t x y q r
  generates : ∀ K : IntermediateField ℝ ParamField, intoFrac t ∈ K → intoFrac x ∈ K →
    intoFrac y ∈ K → ∀ i : Fin 2, intoFrac (MvPolynomial.X i) ∈ K


lemma eval_aeval_param (x : Fin 2 → ℝ) (T : ParamRing) (p : ℝ[X]) :
    MvPolynomial.eval x (Polynomial.aeval T p) = p.eval (MvPolynomial.eval x T) := by
  let e : ParamRing →ₐ[ℝ] ℝ := MvPolynomial.aeval x
  exact (Polynomial.aeval_algHom_apply e T p).symm

lemma frac_const (r : ℝ) : intoFrac (MvPolynomial.C r) = algebraMap ℝ ParamField r :=
  intoFrac.commutes r

noncomputable def linearModel (r ε : ℝ) (he : ε ^ 2 = 1) :
    TubeModel (Polynomial.C ε * (Polynomial.X - Polynomial.C r)) := by
  let U : ParamRing := MvPolynomial.X 0
  let V : ParamRing := MvPolynomial.X 1
  let T := MvPolynomial.C r + MvPolynomial.C ε * (U ^ 2 + V ^ 2)
  refine ⟨T, U, V, ?_, ?_, ?_⟩
  · simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, T, MvPolynomial.algebraMap_eq]
    rw [add_sub_cancel_left, ← mul_assoc, ← pow_two, ← map_pow, he, map_one, one_mul]
  · intro t ht
    refine ⟨∅, fun x y hxy _ => ?_⟩
    have hvU : MvPolynomial.eval (![x, y] : Fin 2 → ℝ) U = x := by simp [U]
    have hvV : MvPolynomial.eval (![x, y] : Fin 2 → ℝ) V = y := by simp [V]
    refine ⟨![x, y], ?_, hvU, hvV⟩
    dsimp only [T]
    rw [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, map_add, map_pow, map_pow, hvU, hvV]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hxy
    rw [hxy, ← mul_assoc, ← pow_two, he, one_mul]
    ring
  · intro K _ hx hy i
    fin_cases i
    · exact hx
    · exact hy

noncomputable def quadraticModel (r s : ℝ) : TubeModel (shiftedQuadratic r s) := by
  let U : ParamRing := MvPolynomial.X 0
  let V : ParamRing := MvPolynomial.X 1
  let L := V * (MvPolynomial.C (2 * s) + U * V)
  let T := MvPolynomial.C r + MvPolynomial.C (1/2 : ℝ) * (U + L)
  let X := MvPolynomial.C s + U * V
  let Y := MvPolynomial.C (1/2 : ℝ) * (U - L)
  have evals (v : Fin 2 → ℝ) :
      MvPolynomial.eval v T = r + (v 0 + v 1 * (2*s + v 0*v 1)) / 2 ∧
      MvPolynomial.eval v X = s + v 0*v 1 ∧
      MvPolynomial.eval v Y = (v 0 - v 1 * (2*s + v 0*v 1)) / 2 := by
    simp only [T, X, Y, L, U, V, map_add, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    constructor
    · ring
    · exact ⟨trivial, by ring⟩
  refine ⟨T, X, Y, ?_, ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    simp only [map_add, map_pow, eval_aeval_param, (evals v).1, (evals v).2.1, (evals v).2.2,
      shiftedQuadratic, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    ring
  · classical
    intro t ht
    refine ⟨{(s, r-t), (-s, r-t)}, fun x y hxy hne => ?_⟩
    let u := t - r + y
    have hrad : x ^ 2 + y ^ 2 = (t-r)^2+s^2 := by simpa [shiftedQuadratic] using hxy
    have hu : u ≠ 0 := by
      intro hz
      have hy : y = r-t := by dsimp [u] at hz; linarith
      have hx : x ^ 2 = s ^ 2 := by rw [hy] at hrad; nlinarith
      have hx' : (x-s)*(x+s) = 0 := by nlinarith
      rcases mul_eq_zero.mp hx' with h | h
      · have he : x = s := by linarith
        exact hne (by simp [he, hy])
      · have he : x = -s := by linarith
        exact hne (by simp [he, hy])
    let v := (x-s)/u
    have huv : u*v = x-s := mul_div_cancel₀ _ hu
    have hL : v*(2*s+u*v) = t-r-y := by
      apply mul_left_cancel₀ hu
      calc
        _ = (x-s) * (2*s + (x-s)) := by rw [← mul_assoc, huv]
        _ = u * (t-r-y) := by dsimp [u]; nlinarith
    refine ⟨![u,v], ?_⟩
    have ev := evals ![u,v]
    change MvPolynomial.eval ![u,v] T = r+(u+v*(2*s+u*v))/2 ∧
      MvPolynomial.eval ![u,v] X = s+u*v ∧
      MvPolynomial.eval ![u,v] Y = (u-v*(2*s+u*v))/2 at ev
    rw [ev.1, ev.2.1, ev.2.2, hL, huv]
    dsimp [u]
    exact ⟨by ring, by ring, by ring⟩
  · intro K hT hX hY i
    have hU : U = T - MvPolynomial.C r + Y := by
      apply MvPolynomial.funext
      intro v
      simp only [map_add, map_sub, MvPolynomial.eval_C, (evals v).1, (evals v).2.2]
      simp only [U, MvPolynomial.eval_X]
      ring
    have hu : intoFrac U ∈ K := by
      rw [hU, map_add, map_sub, frac_const]
      exact K.add_mem (K.sub_mem hT (K.algebraMap_mem r)) hY
    have hu0 : intoFrac U ≠ 0 := fun h =>
      MvPolynomial.X_ne_zero (R := ℝ) (0 : Fin 2) (frac_inj (h.trans (map_zero intoFrac).symm))
    have hV : intoFrac V = (intoFrac X - algebraMap ℝ ParamField s) / intoFrac U := by
      change intoFrac V = (intoFrac (MvPolynomial.C s + U*V) - algebraMap ℝ ParamField s) / intoFrac U
      rw [map_add, map_mul, frac_const, add_sub_cancel_left]
      exact (mul_div_cancel_left₀ _ hu0).symm
    have hv : intoFrac V ∈ K := by
      rw [hV]
      exact K.div_mem (K.sub_mem hX (K.algebraMap_mem s)) hu
    fin_cases i
    · exact hu
    · exact hv

lemma inverse_transform {K : Type} [Field K] (a c d x y : K) (ha : a * (c ^ 2 + d ^ 2) ≠ 0) :
    (c * (a * (c * x - d * y)) + d * (a * (d * x + c * y))) / (a * (c ^ 2 + d ^ 2)) = x ∧
    (c * (a * (d * x + c * y)) - d * (a * (c * x - d * y))) / (a * (c ^ 2 + d ^ 2)) = y := by
  constructor <;> apply (div_eq_iff ha).mpr <;> ring

lemma scaled_cover {q ρ a g h : ℝ[X]} (M : TubeModel q)
    (hρ : ρ = a^2 * (g^2 + h^2) * q) {t : ℝ} (ht : 0 < ρ.eval t) :
    coversCircle M.t
      (Polynomial.aeval M.t a * (Polynomial.aeval M.t g * M.x - Polynomial.aeval M.t h * M.y))
      (Polynomial.aeval M.t a * (Polynomial.aeval M.t h * M.x + Polynomial.aeval M.t g * M.y)) ρ t := by
  classical
  let A := a.eval t
  let C := g.eval t
  let D := h.eval t
  let N := A * (C^2+D^2)
  have hr : ρ.eval t = A^2 * (C^2+D^2) * q.eval t := by
    rw [hρ]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, A, C, D]
  have he : 0 < A^2 * (C^2+D^2) := by
    apply lt_of_le_of_ne (by positivity)
    intro hz
    rw [← hz, zero_mul] at hr
    exact ht.ne' hr
  have hq : 0 < q.eval t := (mul_pos_iff_of_pos_left he).mp (hr ▸ ht)
  have hn : N ≠ 0 := mul_ne_zero (fun h => by simp [h] at he)
    (fun h => by rw [h, mul_zero] at he; exact (lt_irrefl _ he))
  obtain ⟨E, hE⟩ := M.coverage t hq
  let f := fun z : ℝ × ℝ => (A * (C*z.1-D*z.2), A * (D*z.1+C*z.2))
  refine ⟨E.image f, fun x y hxy hne => ?_⟩
  let u := (C*x+D*y)/N
  let v := (C*y-D*x)/N
  have huv : f (u,v) = (x,y) := by
    apply Prod.ext
    · calc
        _ = (N*x)/N := by dsimp only [f, u, v, N]; ring
        _ = _ := mul_div_cancel_left₀ _ hn
    · calc
        _ = (N*y)/N := by dsimp only [f, u, v, N]; ring
        _ = _ := mul_div_cancel_left₀ _ hn
  have hnorm : u^2+v^2 = q.eval t := by
    dsimp only [u, v]
    rw [div_pow, div_pow, ← add_div]
    apply (div_eq_iff (pow_ne_zero _ hn)).mpr
    calc
      _ = (C^2+D^2)*(x^2+y^2) := by ring
      _ = _ := by rw [hxy, hr]; dsimp [N]; ring
  have hexc : (u,v) ∉ E := fun hz => hne (huv ▸ Finset.mem_image_of_mem f hz)
  obtain ⟨z, hz, hzx, hzy⟩ := hE u v hnorm hexc
  refine ⟨z, hz, ?_, ?_⟩
  · simpa only [map_mul, map_sub, eval_aeval_param, hz, hzx, hzy] using congrArg Prod.fst huv
  · simpa only [map_mul, map_add, eval_aeval_param, hz, hzx, hzy] using congrArg Prod.snd huv

lemma lift_tube_model {ρ q a g h b : ℝ[X]} {F num D : Polys ℝ 2}
    (hF : ∀ z : Polys ℝ 2, MvPolynomial.aeval (profile ρ b) z = 0 ↔ F ∣ z)
    (hd : MvPolynomial.aeval (profile ρ b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile ρ b) num = Polynomial.X * MvPolynomial.aeval (profile ρ b) D)
    (M : TubeModel q) (hr : ρ = a^2 * (g^2+h^2) * q) (hpos : ∃ t : ℝ, 0 < ρ.eval t) :
    ∃ P : Fin 3 → ParamRing, ProperParametrizes (surfaceEquation F) P := by
  let A := Polynomial.aeval M.t a
  let C := Polynomial.aeval M.t g
  let E := Polynomial.aeval M.t h
  let X := A * (C*M.x-E*M.y)
  let Y := A * (E*M.x+C*M.y)
  let P := coordinates M.t X Y b
  have hh : X^2+Y^2 = Polynomial.aeval M.t ρ := by
    dsimp [X, Y]
    rw [show (A * (C * M.x - E * M.y)) ^ 2 + (A * (E * M.x + C * M.y)) ^ 2 =
      A ^ 2 * ((C * M.x - E * M.y) ^ 2 + (E * M.x + C * M.y) ^ 2) by ring,
      norm_pair, M.radial, hr]
    simp only [map_mul, map_add, map_pow, A, C, E, mul_assoc]
  have hCov : ∀ t : ℝ, 0 < ρ.eval t → coversCircle M.t X Y ρ t := fun t ht => scaled_cover M hr ht
  have hP : Parametrizes (surfaceEquation F) P := param_of_circles hF hh hpos hCov
  have hT : intoFrac M.t ∈ coordinateField P := parameter_in_field hF hP hd hn hh.symm rfl
  have hX : intoFrac X ∈ coordinateField P := field_contains_coord P 0
  have hY : intoFrac Y ∈ coordinateField P := field_contains_coord P 1
  have hA : intoFrac A ∈ coordinateField P := by
    dsimp only [A]
    rw [← Polynomial.aeval_algHom_apply]
    exact field_contains_eval _ hT a
  have hC : intoFrac C ∈ coordinateField P := by
    dsimp only [C]
    rw [← Polynomial.aeval_algHom_apply]
    exact field_contains_eval _ hT g
  have hE : intoFrac E ∈ coordinateField P := by
    dsimp only [E]
    rw [← Polynomial.aeval_algHom_apply]
    exact field_contains_eval _ hT h
  obtain ⟨t, ht⟩ := hpos
  obtain ⟨v, hv⟩ := covers_reaches ht (hCov t ht)
  have hN : intoFrac A * (intoFrac C ^ 2 + intoFrac E ^ 2) ≠ 0 := by
    intro hz
    have hz' : A * (C^2+E^2) = 0 := frac_inj (by simpa only [map_mul, map_add, map_pow, map_zero] using hz)
    have he := congrArg (fun R : ParamRing => MvPolynomial.eval v R) hz'
    simp only [map_mul, map_add, map_pow, map_zero, A, C, E, eval_aeval_param, hv] at he
    rw [hr, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_pow] at ht
    have hp : a.eval t ^ 2 * (g.eval t ^ 2+h.eval t ^ 2) ≠ 0 := left_ne_zero_of_mul ht.ne'
    exact hp (by rcases mul_eq_zero.mp he with h | h <;> simp [h])
  let K := coordinateField P
  have hden : intoFrac A * (intoFrac C ^ 2 + intoFrac E ^ 2) ∈ K :=
    by simpa only [pow_two] using K.mul_mem hA (K.add_mem (K.mul_mem hC hC) (K.mul_mem hE hE))
  have hInv := inverse_transform (intoFrac A) (intoFrac C) (intoFrac E) (intoFrac M.x) (intoFrac M.y) hN
  have hInv₁ : (intoFrac C * intoFrac X + intoFrac E * intoFrac Y) /
      (intoFrac A * (intoFrac C ^ 2 + intoFrac E ^ 2)) = intoFrac M.x := by
    simpa only [X, Y, map_mul, map_add, map_sub] using hInv.1
  have hInv₂ : (intoFrac C * intoFrac Y - intoFrac E * intoFrac X) /
      (intoFrac A * (intoFrac C ^ 2 + intoFrac E ^ 2)) = intoFrac M.y := by
    simpa only [X, Y, map_mul, map_add, map_sub] using hInv.2
  have hx : intoFrac M.x ∈ K := hInv₁ ▸ K.div_mem (K.add_mem (K.mul_mem hC hX) (K.mul_mem hE hY)) hden
  have hy : intoFrac M.y ∈ K := hInv₂ ▸ K.div_mem (K.sub_mem (K.mul_mem hC hY) (K.mul_mem hE hX)) hden
  exact ⟨P, param_from_coordinateField hP (M.generates K hT hx hy)⟩


noncomputable def cylinderParameter (r e : ℝ) : ParamRing :=
  MvPolynomial.C r + MvPolynomial.C e * MvPolynomial.X 0 +
    (1 + MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1

lemma cylinder_parameter_root (a : ℝ[X]) (ha : 0 < a.natDegree) :
    ∃ r e : ℝ, ∃ W : ParamRing,
      Polynomial.aeval (cylinderParameter r e) a = (1 + MvPolynomial.X 0 ^ 2) * W := by
  by_cases h : ∃ r : ℝ, a.eval r = 0
  · obtain ⟨r, hr⟩ := h
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    refine ⟨r, 0, MvPolynomial.X 1 * Polynomial.aeval (cylinderParameter r 0) g, ?_⟩
    conv_lhs => rw [hg, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    simp only [cylinderParameter, map_zero, zero_mul, add_zero, add_sub_cancel_left, mul_assoc]
  · push Not at h
    obtain ⟨r, e, he, g, hg⟩ := quadratic_factor a ha h
    let K := cylinderParameter r e
    let U : ParamRing := MvPolynomial.X 0
    let V : ParamRing := MvPolynomial.X 1
    let B : ParamRing := 1 + U^2
    let v : ParamRing := MvPolynomial.C e
    refine ⟨r, e, (v^2+2*v*U*V+B*V^2) * Polynomial.aeval K g, ?_⟩
    conv_lhs => rw [hg, map_mul]
    have heq : Polynomial.aeval K (shiftedQuadratic r e) = B * (v^2+2*v*U*V+B*V^2) := by
      simp only [shiftedQuadratic, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, K, cylinderParameter, B, v, U, V]
      ring
    rw [heq, mul_assoc]

lemma cylinder_lift {a b : ℝ[X]} {F num D : Polys ℝ 2} (s : ℝ)
    (ha : 0 < a.natDegree) (hr : ∃ t : ℝ, 0 < (Polynomial.C (s^2) * a^2).eval t)
    (hF : ∀ z : Polys ℝ 2, MvPolynomial.aeval (profile (Polynomial.C (s^2) * a^2) b) z = 0 ↔ F ∣ z)
    (hd : MvPolynomial.aeval (profile (Polynomial.C (s^2) * a^2) b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile (Polynomial.C (s^2) * a^2) b) num =
      Polynomial.X * MvPolynomial.aeval (profile (Polynomial.C (s^2) * a^2) b) D) :
    ∃ P : Fin 3 → ParamRing, ProperParametrizes (surfaceEquation F) P := by
  classical
  obtain ⟨r, e, W, hW⟩ := cylinder_parameter_root a ha
  let T := cylinderParameter r e
  let U : ParamRing := MvPolynomial.X 0
  let V : ParamRing := MvPolynomial.X 1
  let B : ParamRing := 1+U^2
  let E := MvPolynomial.C s * Polynomial.aeval T a
  let X := MvPolynomial.C s * W * (1-U^2)
  let Y := MvPolynomial.C s * W * (2*U)
  let R := Polynomial.C (s^2) * a^2
  let P := coordinates T X Y b
  have hW' : Polynomial.aeval T a = B*W := hW
  have hRad : X^2+Y^2 = Polynomial.aeval T R := by
    simp only [R, map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
      hW', map_pow, X, Y, B]
    ring
  have hTparams (u v : ℝ) : MvPolynomial.eval ![u,v] T = r+e*u+(1+u^2)*v := by
    simp [T, cylinderParameter]
  have hCov (t : ℝ) (ht : 0 < R.eval t) : coversCircle T X Y R t := by
    let E₀ := s*a.eval t
    have hR : R.eval t = E₀^2 := by simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, E₀]; ring
    refine ⟨{(-E₀,0)}, fun x y hxy hne => ?_⟩
    rw [hR] at hxy
    have hd : E₀+x ≠ 0 := by
      intro heq
      have hx : x = -E₀ := by linarith
      have hy2 : y^2 = 0 := by rw [hx, neg_sq] at hxy; linarith
      have hy := pow_eq_zero_iff (n := 2) (by decide) |>.mp hy2
      exact hne (by simp [hx, hy])
    let u := y/(E₀+x)
    have hu : (E₀+x)*u = y := mul_div_cancel₀ _ hd
    have huB : (1+u^2)*(E₀+x) = 2*E₀ := by
      apply mul_right_cancel₀ hd
      calc
        _ = (E₀+x)^2 + ((E₀+x)*u)^2 := by ring
        _ = _ := by rw [hu]; nlinarith only [hxy]
    have hX : E₀*(1-u^2) = x*(1+u^2) := by nlinarith only [huB]
    have hY : E₀*(2*u) = y*(1+u^2) := by
      rw [← hu]
      linear_combination -u*huB
    have hb : 0 < 1+u^2 := by positivity
    let v := (t-r-e*u)/(1+u^2)
    let z : Fin 2 → ℝ := ![u,v]
    have hta : MvPolynomial.eval z T = t := by
      rw [show MvPolynomial.eval z T = _ from hTparams u v]
      dsimp only [v]
      rw [mul_div_cancel₀ _ hb.ne']
      ring
    have hzu : MvPolynomial.eval z U = u := by simp [z, U]
    have hB : MvPolynomial.eval z B = 1+u^2 := by
      simp only [B, map_add, map_one, map_pow, hzu]
    have hWa : a.eval t = (1+u^2)*MvPolynomial.eval z W := by
      have h := congrArg (fun p : ParamRing => MvPolynomial.eval z p) hW'
      simpa only [eval_aeval_param, hta, map_mul, hB] using h
    refine ⟨z, hta, ?_, ?_⟩
    · apply mul_right_cancel₀ hb.ne'
      simp only [X, map_mul, MvPolynomial.eval_C, map_sub, map_one, map_pow, hzu]
      have hh : (s * MvPolynomial.eval z W * (1-u^2)) * (1+u^2) = E₀*(1-u^2) := by
        dsimp only [E₀]
        rw [hWa]
        ring
      exact hh.trans hX
    · apply mul_right_cancel₀ hb.ne'
      simp only [Y, map_mul, MvPolynomial.eval_C, map_ofNat, hzu]
      have hh : (s * MvPolynomial.eval z W * (2*u)) * (1+u^2) = E₀*(2*u) := by
        dsimp only [E₀]
        rw [hWa]
        ring
      exact hh.trans hY
  have hP : Parametrizes (surfaceEquation F) P := param_of_circles hF hRad hr hCov
  have hT : intoFrac T ∈ coordinateField P := parameter_in_field hF hP hd hn hRad.symm rfl
  let K := coordinateField P
  have hx : intoFrac X ∈ K := field_contains_coord P 0
  have hy : intoFrac Y ∈ K := field_contains_coord P 1
  have he : intoFrac E ∈ K := by
    dsimp only [E]
    rw [map_mul, frac_const, ← Polynomial.aeval_algHom_apply]
    exact K.mul_mem (K.algebraMap_mem s) (field_contains_eval K hT a)
  have hDen : intoFrac (E+X) ≠ 0 := by
    intro hz
    have hz' : E+X = 0 := frac_inj (hz.trans (map_zero intoFrac).symm)
    obtain ⟨t, ht⟩ := hr
    let E₀ := s*a.eval t
    have hR : R.eval t = E₀^2 := by simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, E₀]; ring
    have hE0 : E₀ ≠ 0 := fun hh => by
      change 0 < R.eval t at ht
      rw [hR, hh, zero_pow (by decide : 2 ≠ 0)] at ht
      exact (lt_irrefl 0 ht)
    let z : Fin 2 → ℝ := ![0, t-r]
    have hzT : MvPolynomial.eval z T = t := by simpa [z] using hTparams 0 (t-r)
    have hWz : MvPolynomial.eval z W = a.eval t := by
      have hh := congrArg (fun p : ParamRing => MvPolynomial.eval z p) hW'
      simpa [B, U, z, eval_aeval_param, hzT] using hh.symm
    have he := congrArg (fun p : ParamRing => MvPolynomial.eval z p) hz'
    have hhE : MvPolynomial.eval z E = E₀ := by
      simp only [E, map_mul, MvPolynomial.eval_C, eval_aeval_param, hzT, E₀]
    have hhX : MvPolynomial.eval z X = E₀ := by simp [X, U, z, hWz, E₀]
    rw [map_add, map_zero, hhE, hhX] at he
    exact hE0 (by linarith)
  have hYeq : Y = U * (E+X) := by
    simp only [Y, E, X, hW', B]
    ring
  have hU : intoFrac U = intoFrac Y / intoFrac (E+X) := by
    rw [hYeq, map_mul, mul_div_cancel_right₀ _ hDen]
  have hu : intoFrac U ∈ K := by
    rw [hU, map_add]
    exact K.div_mem hy (K.add_mem he hx)
  have hB0 : intoFrac B ≠ 0 := by
    intro hz
    have hz' : B = 0 := frac_inj (hz.trans (map_zero intoFrac).symm)
    have hh := congrArg (fun p : ParamRing => MvPolynomial.eval (fun _ => 0) p) hz'
    simp [B, U] at hh
  have hv : intoFrac V ∈ K := by
    have htv : intoFrac T - algebraMap ℝ ParamField r - algebraMap ℝ ParamField e * intoFrac U =
        intoFrac B * intoFrac V := by
      simp only [T, cylinderParameter, map_add, map_mul, frac_const, B, U, V]
      ring
    have heq : intoFrac V =
        (intoFrac T - algebraMap ℝ ParamField r - algebraMap ℝ ParamField e * intoFrac U) / intoFrac B := by
      rw [htv, mul_div_cancel_left₀ _ hB0]
    rw [heq]
    apply K.div_mem (K.sub_mem (K.sub_mem hT (K.algebraMap_mem r)) (K.mul_mem (K.algebraMap_mem e) hu))
    simpa only [B, map_add, map_one, map_pow, pow_two, map_mul] using K.add_mem K.one_mem (K.mul_mem hu hu)
  refine ⟨P, param_from_coordinateField hP (fun i => ?_)⟩
  fin_cases i
  · exact hu
  · exact hv


lemma make_parametrization {p a b : ℝ[X]} {F num D : Polys ℝ 2}
    (hp : Squarefree p) (hRoots : ∀ r s : ℝ, p.eval r = 0 → p.eval s = 0 → r = s)
    (hdeg : 0 < (p*a^2).natDegree)
    (hpos : ∃ t : ℝ, 0 < (p*a^2).eval t)
    (hF : ∀ z : Polys ℝ 2, MvPolynomial.aeval (profile (p*a^2) b) z = 0 ↔ F ∣ z)
    (hd : MvPolynomial.aeval (profile (p*a^2) b) D ≠ 0)
    (hn : MvPolynomial.aeval (profile (p*a^2) b) num =
      Polynomial.X * MvPolynomial.aeval (profile (p*a^2) b) D) :
    ∃ P : Fin 3 → ParamRing, ProperParametrizes (surfaceEquation F) P := by
  by_cases hroot : ∃ r : ℝ, p.eval r = 0
  · obtain ⟨r, hr⟩ := hroot
    obtain ⟨q, hpq, hq⟩ := root_split hp hr (fun t ht => hRoots t r ht hr)
    obtain ⟨ε, g, h, he, hqeq, _⟩ := rootless_norm q hq
    have he₂ : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hρ : p*a^2 = a^2*(g^2+h^2)*(Polynomial.C ε * (Polynomial.X-Polynomial.C r)) := by
      rw [hpq, hqeq]
      ring
    exact lift_tube_model hF hd hn (linearModel r ε he₂) hρ hpos
  · push Not at hroot
    by_cases hpDeg : 0 < p.natDegree
    · obtain ⟨r, v, hv, q, heq⟩ := quadratic_factor p hpDeg hroot
      have hq (t : ℝ) : q.eval t ≠ 0 := fun hz =>
        hroot t (by rw [heq, Polynomial.eval_mul, hz, mul_zero])
      obtain ⟨ε, g, h, hε, hnorm, hposNorm⟩ := rootless_norm q hq
      have he1 : ε = 1 := by
        rcases hε with h | h
        · exact h
        · obtain ⟨t, ht⟩ := hpos
          rw [heq, hnorm, h, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
            Polynomial.eval_pow] at ht
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (shiftedQuadratic_pos r hv t).le (by linarith [hposNorm t]))
            (sq_nonneg _)) ht).elim
      have hρ : p*a^2 = a^2*(g^2+h^2)*shiftedQuadratic r v := by
        rw [heq, hnorm, he1, map_one, one_mul]
        ring
      exact lift_tube_model hF hd hn (quadraticModel r v) hρ hpos
    · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : p.natDegree = 0)
      obtain ⟨t, ht⟩ := hpos
      have hc' : 0 < c := by
        rw [← hc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at ht
        by_contra! hz
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg _))) ht
      have haDeg : 0 < a.natDegree := by
        by_contra! ha
        obtain ⟨d, hd'⟩ := Polynomial.natDegree_eq_zero.mp (by omega : a.natDegree = 0)
        have hh : p*a^2 = Polynomial.C (c*d^2) := by rw [← hc, ← hd', map_mul, map_pow]
        rw [hh, Polynomial.natDegree_C] at hdeg
        omega
      have hs : Polynomial.C ((Real.sqrt c)^2) * a^2 = p*a^2 := by rw [Real.sq_sqrt hc'.le, hc]
      apply cylinder_lift (Real.sqrt c) haDeg
      · rw [hs]; exact ⟨t, ht⟩
      · rw [hs]; exact hF
      · rw [hs]; exact hd
      · rw [hs]; exact hn

end OMA.X_arxiv_2501_11976

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11976.main := by
  open OMA.X_arxiv_2501_11976 OMA.S_arxiv_2501_11976 in
  intro F p a b hp hprof hc
  obtain ⟨hF, num, D, hd, hn⟩ := profile_param hprof
  obtain ⟨CP, hCP⟩ := hc
  have hdeg := radius_nonconstant hF hCP
  have hρ : p*a^2 ≠ 0 := fun h => by simp [h] at hdeg
  have ha : a ≠ 0 := fun h => hρ (by simp [h])
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨real_point_from_param hF hP.1, ?_⟩
    obtain ⟨T, hD, hT, hRad, _⟩ := polynomial_parameter hF hd hn hdeg hP.1
    exact at_most_one_root hp ha hRad (fun _ _ hlu hpos => hits_positive_interval hF hn ha hP hD hT hlu hpos)
  · rintro ⟨hs, hRoots⟩
    exact make_parametrization hp hRoots hdeg (smooth_positive hF hρ hd hn hs) hF hd hn
