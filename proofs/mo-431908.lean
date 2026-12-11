import OMAStatements.S_mo_431908
import Mathlib

open OMA.S_mo_431908
open scoped BigOperators

namespace Mo431908

private theorem sum_eq {K : Type} [AddCommMonoid K] {n : ℕ} (f : Fin n → K) :
    finSumK f = ∑ j, f j := by
  induction n with
  | zero => simp [finSumK]
  | succ n ih =>
    rw [finSumK, Fin.sum_univ_succ, ih]
    rfl

private noncomputable def linear {K : Type} [Field K] {m n : ℕ} (f : LinMap K m n) :
    (Fin m → K) →ₗ[K] (Fin n → K) := Matrix.toLin' f

private theorem linear_apply {K : Type} [Field K] {m n : ℕ}
    (f : LinMap K m n) (v : Fin m → K) : linear f v = linApply f v := by
  funext j
  exact (congrFun (Matrix.toLin'_apply (f : Matrix (Fin n) (Fin m) K) v) j).trans
    (sum_eq _).symm

private noncomputable abbrev matrix {K : Type} [Field K] {m n : ℕ}
    (f : (Fin m → K) →ₗ[K] (Fin n → K)) : LinMap K m n := LinearMap.toMatrix' f

private theorem linear_matrix {K : Type} [Field K] {m n : ℕ}
    (f : (Fin m → K) →ₗ[K] (Fin n → K)) : linear (matrix f) = f := by
  simp [linear]

private theorem linear_inj {K : Type} [Field K] {m n : ℕ} (f : LinMap K m n) :
    Function.Injective (linear f) ↔ IsInjective f := by
  simp only [Function.Injective, IsInjective, linear_apply]

private theorem linear_surj {K : Type} [Field K] {m n : ℕ} (f : LinMap K m n) :
    Function.Surjective (linear f) ↔ IsSurjective f := by
  simp only [Function.Surjective, IsSurjective, linear_apply]

private theorem linear_exact {K : Type} [Field K] {a b c : ℕ}
    (f : LinMap K a b) (g : LinMap K b c) :
    (linear f).range = (linear g).ker ↔ ExactAt f g := by
  rw [SetLike.ext_iff]
  simp only [LinearMap.mem_range, LinearMap.mem_ker, linear_apply, ExactAt, Pi.zero_def, iff_comm]

private theorem linear_comp {K : Type} [Field K] {a b c : ℕ}
    (i : LinMap K b c) (p : LinMap K a b) :
    linear (linComp i p) = (linear i).comp (linear p) := by
  let I : Matrix (Fin c) (Fin b) K := i
  let P : Matrix (Fin b) (Fin a) K := p
  have hp : (I * P : Matrix (Fin c) (Fin a) K) = linComp i p := by
    funext j k
    exact (sum_eq _).symm
  exact (congrArg (fun M : LinMap K a c => linear M) hp.symm).trans (Matrix.toLin'_mul I P)

private theorem rank_factor {K : Type} [Field K] {m n : ℕ} (f : LinMap K m n) :
    HasRank f (Module.finrank K (linear f).range) := by
  classical
  let e := (Module.finBasis K (linear f).range).equivFun
  let p := matrix (e.toLinearMap.comp (linear f).rangeRestrict)
  let i := matrix ((linear f).range.subtype.comp e.symm.toLinearMap)
  refine ⟨p, i, (linear_surj p).mp ?_, (linear_inj i).mp ?_, ?_⟩
  · rw [linear_matrix]
    exact e.surjective.comp (fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩)
  · rw [linear_matrix]
    exact Subtype.val_injective.comp e.symm.injective
  · have hinj : Function.Injective (linear (K := K) (m := m) (n := n)) :=
      Matrix.toLin'.injective
    apply hinj
    rw [linear_comp, linear_matrix, linear_matrix]
    apply LinearMap.ext
    intro v
    change (linear f) v = (↑(e.symm (e ((linear f).rangeRestrict v))) : Fin n → K)
    rw [e.symm_apply_apply]
    rfl

private theorem dimensions {K : Type} [Field K] (les : DivisorCohomologyLES K) :
      les.h0O ≤ les.h0L ∧
      (∃ k : Nat, k ≤ les.h1O ∧
        HasRank les.alpha (les.h1O - k) ∧
        les.h0LD = (les.h0L - les.h0O) + k ∧
        (k = 0 ↔ IsSurjective les.res) ∧
        (k = 0 ↔ IsInjective les.alpha)) ∧
      (les.h1L < les.h1O → les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res) ∧
      (les.h1O = 0 → les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res) := by
  let k := Module.finrank K (linear les.alpha).ker
  have hi := (linear_exact _ _).mpr les.exact_h0L
  have hr := (linear_exact _ _).mpr les.exact_h0LD
  have hd := (linear_exact _ _).mpr les.exact_h1O
  have hio := LinearMap.finrank_range_of_inj (f := linear les.iota)
    ((linear_inj _).mpr les.iota_inj)
  rw [Module.finrank_fin_fun] at hio
  have r := (linear les.res).finrank_range_add_finrank_ker
  have d := (linear les.delta).finrank_range_add_finrank_ker
  have a := (linear les.alpha).finrank_range_add_finrank_ker
  rw [← hi, hio, Module.finrank_fin_fun] at r
  rw [← hr, hd, Module.finrank_fin_fun] at d
  rw [Module.finrank_fin_fun] at a
  change _ + k = _ at a
  change k + _ = _ at d
  have bound := Submodule.finrank_le (linear les.alpha).range
  rw [Module.finrank_fin_fun] at bound
  have hsurj : k = 0 ↔ IsSurjective les.res := by
    rw [← linear_surj, ← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq,
      Module.finrank_fin_fun]
    omega
  have hinj : k = 0 ↔ IsInjective les.alpha := by
    rw [← linear_inj, ← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero
  have hRank := rank_factor les.alpha
  rw [show Module.finrank K (linear les.alpha).range = les.h1O - k by omega] at hRank
  refine ⟨by omega, ⟨k, by omega, hRank, by omega, hsurj, hinj⟩, ?_, ?_⟩
  · exact fun h => ⟨by omega, fun hs => by have := hsurj.mpr hs; omega⟩
  · exact fun h => ⟨by omega, hsurj.mp (by omega)⟩

private theorem intersection_even (a b : ℤ) :
    ∃ q : ℤ, f1Inter a b (a - 2) (b - 3) = 2 * q := by
  let x := a / 2
  have h : a = 2 * x ∨ a = 2 * x + 1 := by dsimp [x]; omega
  rcases h with ha | ha
  · refine ⟨-(2 * x ^ 2) - x + 2 * x * b - b, ?_⟩
    rw [ha]
    unfold f1Inter
    ring
  · refine ⟨-(2 * x ^ 2) - 3 * x - 1 + 2 * x * b, ?_⟩
    rw [ha]
    unfold f1Inter
    ring

private theorem f1_unique (a b : ℤ) (he : IsEffectiveF1 a b)
    (h : ∀ t : ℤ, f1HilbPoly a b t = f1HilbPoly 0 2 t) : a = 0 ∧ b = 2 := by
  have h0 := h 0
  have h1 := h 1
  norm_num [f1HilbPoly, f1Inter] at h0 h1
  have hab : a + b = 2 := by linarith
  obtain ⟨ha, hb⟩ := he
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases this with rfl | rfl | rfl
  · omega
  · have : b = 1 := by omega
    subst b
    norm_num [f1HilbPoly, f1Inter] at h0
  · have : b = 0 := by omega
    subst b
    norm_num [f1HilbPoly, f1Inter] at h0

private theorem f1_point (t : ℤ) : f1HilbPoly 1 1 t + 1 = f1HilbPoly 0 2 t := by
  norm_num [f1HilbPoly, f1Inter]
  ring

private def headTail {K : Type} [Field K] {m n : ℕ}
    (f : (Fin m → K) →ₗ[K] K) (g : (Fin m → K) →ₗ[K] (Fin n → K)) :
    (Fin m → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun v := Fin.cases (f v) (g v)
  map_add' u v := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_smul' c v := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

private theorem enriques (m : ℕ) :
    ∃ les : DivisorCohomologyLES F2,
      les.h0O = 1 ∧ les.h0L = m + 1 ∧ les.h1O = 1 ∧ les.h1L = 0 ∧
      les.h0LD = m + 1 ∧ les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res := by
  let i : (Fin 1 → F2) →ₗ[F2] (Fin (m + 1) → F2) := headTail (LinearMap.proj 0) 0
  let r : (Fin (m + 1) → F2) →ₗ[F2] (Fin (m + 1) → F2) :=
    headTail 0 (LinearMap.pi fun j => LinearMap.proj j.succ)
  let d : (Fin (m + 1) → F2) →ₗ[F2] (Fin 1 → F2) := headTail (LinearMap.proj 0) 0
  let a : (Fin 1 → F2) →ₗ[F2] (Fin 0 → F2) := 0
  have is (v) (j : Fin m) : i v j.succ = 0 := rfl
  have r0 (v) : r v 0 = 0 := rfl
  have rs (v) (j : Fin m) : r v j.succ = v j.succ := rfl
  have d0 (v) : d v 0 = v 0 := rfl
  have hinj : Function.Injective i := by
    intro u v h
    funext j
    fin_cases j
    exact congrFun h 0
  have hir : i.range = r.ker := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      funext j
      refine Fin.cases (r0 _) (fun j => ?_) j
      rw [rs, is]
      rfl
    · intro h
      refine ⟨fun _ => v 0, ?_⟩
      funext j
      refine Fin.cases rfl (fun j => ?_) j
      exact (congrFun h j.succ).symm
  have hrd : r.range = d.ker := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      funext j
      fin_cases j
      exact (d0 _).trans (r0 w)
    · intro h
      refine ⟨v, ?_⟩
      funext j
      refine Fin.cases ((congrFun h 0).symm.trans (d0 v)) (fun j => rs v j) j
  have hda : d.range = a.ker := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨fun _ => v 0, ?_⟩
      funext j
      fin_cases j
      rfl
  let les : DivisorCohomologyLES F2 :=
    { h0O := 1, h0L := m + 1, h0LD := m + 1, h1O := 1, h1L := 0
      iota := matrix i, res := matrix r
      delta := matrix d, alpha := matrix a
      iota_inj := by rw [← linear_inj, linear_matrix]; exact hinj
      exact_h0L := by rw [← linear_exact, linear_matrix, linear_matrix]; exact hir
      exact_h0LD := by rw [← linear_exact, linear_matrix, linear_matrix]; exact hrd
      exact_h1O := by rw [← linear_exact, linear_matrix, linear_matrix]; exact hda }
  refine ⟨les, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change m + 1 - 1 < m + 1
    omega
  · change ¬ IsSurjective (matrix r)
    rw [← linear_surj, linear_matrix]
    intro h
    obtain ⟨v, hv⟩ := h (fun _ => 1)
    exact zero_ne_one ((r0 v).symm.trans (congrFun hv 0))

private theorem vanishing {K : Type} [Field K] (les : DivisorCohomologyLES K)
    (f : LinMap K 0 les.h1O) (g : LinMap K les.h1O 0) (h : ExactAt f g) :
    les.h1O = 0 ∧ les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res := by
  have hr := (linear_exact f g).mpr h
  have hg : linear g = 0 := by
    apply LinearMap.ext
    intro v
    funext j
    exact Fin.elim0 j
  rw [hg, LinearMap.ker_zero] at hr
  have hdim := (linear f).finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
  have hz : les.h1O = 0 := by omega
  exact ⟨hz, (dimensions les).2.2.2 hz⟩

private theorem binom_choose (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [binom, Nat.choose_succ_succ, ih, ih]

private theorem hyp_step (k e s : ℕ) (he : 1 ≤ e) (hs : e ≤ s) :
    hypHilbPoly (k + 1) e s + (s + k).choose k ≤ hypHilbPoly (k + 1) e (s + 1) := by
  let A := s + (k + 1) + 1
  let B := A - e
  have hAB : B + 1 ≤ A := by dsimp [A, B]; omega
  let U := s + (k + 1)
  have h₀ := Nat.choose_le_choose (k + 2) (show B ≤ A by omega)
  have h₁ := Nat.choose_le_choose (k + 1) (show B ≤ U by dsimp [A, B, U]; omega)
  have h₂ := Nat.choose_le_choose k (show s + k ≤ U by dsimp [U]; omega)
  have hPascal : A.choose (k + 1) = U.choose k + U.choose (k + 1) :=
    Nat.choose_succ_succ' U k
  unfold hypHilbPoly
  simp only [binom_choose]
  rw [show s + 1 + (k + 1) + 1 = A + 1 by dsimp [A]; omega,
      show A + 1 - e = B + 1 by dsimp [A, B]; omega,
      Nat.choose_succ_succ' A (k + 1), Nat.choose_succ_succ' B (k + 1)]
  change A.choose (k + 2) - B.choose (k + 2) + (s + k).choose k ≤
    A.choose (k + 1) + A.choose (k + 2) - (B.choose (k + 1) + B.choose (k + 2))
  omega

private theorem hyp_mono (k e : ℕ) (he : 1 ≤ e) {s t : ℕ} (hs : e ≤ s) (hst : s ≤ t) :
    hypHilbPoly (k + 1) e s ≤ hypHilbPoly (k + 1) e t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    have h := hyp_step k e t he (by omega)
    omega

private theorem div_gap (k e a b t : ℕ) (he : 1 ≤ e) (hab : a < b) (ht : e + b ≤ t) :
    hypDivHilbPoly (k + 1) e a t + (t - b + k).choose k ≤
      hypDivHilbPoly (k + 1) e b t := by
  have h₁ := hyp_step k e (t - b) he (by omega)
  have h₂ := hyp_mono k e he (s := t - b + 1) (t := t - a) (by omega) (by omega)
  have h₃ := hyp_mono k e he (s := t - a) (t := t) (by omega) (by omega)
  unfold hypDivHilbPoly
  omega

private theorem div_unique (n e a b : ℕ) (hn : 1 ≤ n) (he : 1 ≤ e) :
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t → hypDivHilbPoly n e a t = hypDivHilbPoly n e b t) →
    a = b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rintro ⟨T, h⟩
  let t := T + e + a + b
  have ht := h t (by dsimp [t]; omega)
  rcases lt_trichotomy a b with hab | hab | hab
  · have hg := div_gap k e a b t he hab (by dsimp [t]; omega)
    have hp := Nat.choose_pos (n := t - b + k) (k := k) (by omega)
    omega
  · exact hab
  · have hg := div_gap k e b a t he hab (by dsimp [t]; omega)
    have hp := Nat.choose_pos (n := t - a + k) (k := k) (by omega)
    omega

private theorem pow_le_choose_mul (x N k : ℕ) (h : x + k ≤ N) :
    x ^ k ≤ k.factorial * N.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      x ^ (k + 1) = x ^ k * x := by rw [pow_succ]
      _ ≤ (k.factorial * N.choose k) * (N - k) :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = (k + 1).factorial * N.choose (k + 1) := by
        rw [Nat.factorial_succ, Nat.mul_assoc k.factorial, ← Nat.choose_succ_right_eq]
        ac_rfl

private theorem no_extra (n e m m' : ℕ) (p : ℕ → ℕ) (hn : 2 ≤ n) (he : 1 ≤ e)
    (hb : ∃ C T1 : ℕ, ∀ t : ℕ, T1 ≤ t → p t ≤ C * (t + 1) ^ (n - 2))
    (h : ∃ T0 : ℕ, ∀ t : ℕ, T0 ≤ t →
      hypDivHilbPoly n e m' t + p t = hypDivHilbPoly n e m t) :
    m' = m ∧ ∃ T2 : ℕ, ∀ t : ℕ, T2 ≤ t → p t = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  obtain ⟨C, T1, hb⟩ := hb
  obtain ⟨T0, h⟩ := h
  let F := (k + 1).factorial
  let x := T0 + T1 + e + m + m' + F * (C * 3 ^ k) + 1
  let t := 2 * x
  have hx : 0 < x := by dsimp [x]; omega
  have hm : e + m ≤ t := by dsimp [t, x]; omega
  have hm' : e + m' ≤ t := by dsimp [t, x]; omega
  have ht := h t (by dsimp [t, x]; omega)
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · have hg := div_gap (k + 1) e m' m t he hlt hm
    have hc : (t - m + (k + 1)).choose (k + 1) ≤ p t := by omega
    have hbound := hb t (by dsimp [t, x]; omega)
    rw [show k + 1 + 1 - 2 = k by omega] at hbound
    have hpow := pow_le_choose_mul x (t - m + (k + 1)) (k + 1) (by dsimp [t, x]; omega)
    have hsmall : t + 1 ≤ 3 * x := by dsimp [t]; omega
    have hscale : F * (C * 3 ^ k) < x := by dsimp [x]; omega
    have hpos : 0 < x ^ k := pow_pos hx _
    have hcontr : x ^ (k + 1) < x ^ (k + 1) := calc
      x ^ (k + 1) ≤ F * (t - m + (k + 1)).choose (k + 1) := hpow
      _ ≤ F * p t := Nat.mul_le_mul_left _ hc
      _ ≤ F * (C * (t + 1) ^ k) := Nat.mul_le_mul_left _ hbound
      _ ≤ F * (C * (3 * x) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _))
      _ = x ^ k * (F * (C * 3 ^ k)) := by rw [mul_pow]; ac_rfl
      _ < x ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_left hscale hpos
    exact (lt_irrefl _ hcontr).elim
  · refine ⟨heq, T0, fun s hs => ?_⟩
    have hh := h s hs
    rw [heq] at hh
    omega
  · have hg := div_gap (k + 1) e m m' t he hgt hm'
    have hp := Nat.choose_pos (n := t - m' + (k + 1)) (k := k + 1) (by omega)
    omega

end Mo431908

theorem OMA.solution : type_of% @OMA.S_mo_431908.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ les
    exact Mo431908.dimensions les
  · exact ⟨rfl, fun m _ => Mo431908.enriques m⟩
  · exact ⟨Mo431908.intersection_even, Mo431908.f1_unique, Mo431908.f1_point⟩
  · intro K _ _ les f g h
    exact Mo431908.vanishing les f g h
  · exact ⟨fun n e a b hn he _ _ => Mo431908.div_unique n e a b hn he,
      fun n e m m' p hn he _ _ => Mo431908.no_extra n e m m' p hn he⟩
