import OMAStatements.S_mo_431908
import Mathlib

namespace OMA.S_mo_431908

theorem finSumK_eq {K : Type} [AddCommMonoid K] : ∀ {m : Nat} (f : Fin m → K),
    finSumK f = ∑ i, f i
  | 0, _ => by simp [finSumK]
  | m + 1, f => by
    rw [finSumK, Fin.sum_univ_succ, finSumK_eq]
    try rfl

section lin
variable {K : Type} [Field K]

theorem linApply_apply {m n : Nat} (f : LinMap K m n) (v : Fin m → K) (i : Fin n) :
    linApply f v i = ∑ j, f i j * v j := by
  simp [linApply, finSumK_eq]

noncomputable def T {m n : Nat} (f : LinMap K m n) : (Fin m → K) →ₗ[K] (Fin n → K) :=
  Matrix.toLin' (f : Matrix (Fin n) (Fin m) K)

theorem linApply_eq {m n : Nat} (f : LinMap K m n) (v : Fin m → K) :
    linApply f v = T f v := by
  funext i
  rw [linApply_apply]
  rfl

theorem inj_iff {m n : Nat} (f : LinMap K m n) : IsInjective f ↔ Function.Injective (T f) := by
  simp only [IsInjective, linApply_eq]
  rfl

theorem surj_iff {m n : Nat} (f : LinMap K m n) : IsSurjective f ↔ Function.Surjective (T f) := by
  simp only [IsSurjective, linApply_eq]
  rfl

theorem exact_iff {a b c : Nat} (f : LinMap K a b) (g : LinMap K b c) :
    ExactAt f g ↔ LinearMap.ker (T g) = LinearMap.range (T f) := by
  simp only [ExactAt, linApply_eq]
  constructor
  · intro h
    ext v
    exact LinearMap.mem_ker.trans ((h v).trans LinearMap.mem_range.symm)
  · intro h v
    have h2 : v ∈ LinearMap.ker (T g) ↔ v ∈ LinearMap.range (T f) := by rw [h]
    exact LinearMap.mem_ker.symm.trans (h2.trans LinearMap.mem_range)

theorem linComp_eq {a b c : Nat} (g : LinMap K b c) (f : LinMap K a b) :
    linComp g f = LinearMap.toMatrix' (T g ∘ₗ T f) := by
  funext i k
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, ← linApply_eq, ← linApply_eq, linApply_apply]
  simp [linComp, finSumK_eq, linApply_apply, Pi.single_apply]

theorem part1 (les : DivisorCohomologyLES K) :
      les.h0O ≤ les.h0L ∧
      (∃ k : Nat, k ≤ les.h1O ∧
        HasRank les.alpha (les.h1O - k) ∧
        les.h0LD = (les.h0L - les.h0O) + k ∧
        (k = 0 ↔ IsSurjective les.res) ∧
        (k = 0 ↔ IsInjective les.alpha)) ∧
      (les.h1L < les.h1O → les.h0L - les.h0O < les.h0LD ∧ ¬ IsSurjective les.res) ∧
      (les.h1O = 0 → les.h0LD = les.h0L - les.h0O ∧ IsSurjective les.res) := by
  have hι : Function.Injective (T les.iota) := (inj_iff _).1 les.iota_inj
  have e1 := (exact_iff _ _).1 les.exact_h0L
  have e2 := (exact_iff _ _).1 les.exact_h0LD
  have e3 := (exact_iff _ _).1 les.exact_h1O
  have r1 := LinearMap.finrank_range_add_finrank_ker (T les.iota)
  have r2 := LinearMap.finrank_range_add_finrank_ker (T les.res)
  have r3 := LinearMap.finrank_range_add_finrank_ker (T les.delta)
  have r4 := LinearMap.finrank_range_add_finrank_ker (T les.alpha)
  rw [LinearMap.ker_eq_bot.2 hι, finrank_bot] at r1
  rw [e1] at r2
  rw [e2] at r3
  have hle : Module.finrank K (LinearMap.range (T les.alpha)) ≤ les.h1L := by
    have := Submodule.finrank_le (LinearMap.range (T les.alpha))
    simpa using this
  simp only [Module.finrank_fin_fun] at r1 r2 r3 r4
  set k := Module.finrank K (LinearMap.ker (T les.alpha)) with hk
  have hkδ : k = Module.finrank K (LinearMap.range (T les.delta)) := by rw [hk, e3]
  have hs : IsSurjective les.res ↔
      Module.finrank K (LinearMap.range (T les.res)) = les.h0LD := by
    rw [surj_iff, ← LinearMap.range_eq_top]
    constructor
    · intro h; rw [h, finrank_top, Module.finrank_fin_fun]
    · intro h; apply Submodule.eq_top_of_finrank_eq; rw [h, Module.finrank_fin_fun]
  have hi : IsInjective les.alpha ↔ k = 0 := by
    rw [inj_iff, ← LinearMap.ker_eq_bot, hk, Submodule.finrank_eq_zero]
  have hrank : HasRank les.alpha (les.h1O - k) := by
    have hr : Module.finrank K (LinearMap.range (T les.alpha)) =
        Module.finrank K (Fin (les.h1O - k) → K) := by
      rw [Module.finrank_fin_fun]; omega
    let e := LinearEquiv.ofFinrankEq _ _ hr
    let pL : (Fin les.h1O → K) →ₗ[K] (Fin (les.h1O - k) → K) :=
      e.toLinearMap ∘ₗ (T les.alpha).rangeRestrict
    let iL : (Fin (les.h1O - k) → K) →ₗ[K] (Fin les.h1L → K) :=
      (LinearMap.range (T les.alpha)).subtype ∘ₗ e.symm.toLinearMap
    have hcomp : iL ∘ₗ pL = T les.alpha := by
      apply LinearMap.ext; intro v; simp [iL, pL]
    refine ⟨LinearMap.toMatrix' pL, LinearMap.toMatrix' iL, ?_, ?_, ?_⟩
    · refine (surj_iff _).2 ?_; unfold T; rw [Matrix.toLin'_toMatrix']
      exact e.surjective.comp (T les.alpha).surjective_rangeRestrict
    · refine (inj_iff _).2 ?_; unfold T; rw [Matrix.toLin'_toMatrix']
      exact (Submodule.injective_subtype _).comp e.symm.injective
    · rw [show linComp (LinearMap.toMatrix' iL) (LinearMap.toMatrix' pL) =
          LinearMap.toMatrix' (T (LinearMap.toMatrix' iL) ∘ₗ T (LinearMap.toMatrix' pL)) from
          linComp_eq _ _]
      unfold T
      rw [Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', hcomp]
      exact (LinearMap.toMatrix'_toLin' _).symm
  refine ⟨by omega, ⟨k, by omega, hrank, by omega, ?_, hi.symm⟩, ?_, ?_⟩
  · rw [hs]; omega
  · intro h
    refine ⟨by omega, ?_⟩
    rw [hs]; omega
  · intro h
    refine ⟨by omega, ?_⟩
    rw [hs]; omega

end lin

section f2
variable (m : Nat)

def iotaF : LinMap F2 1 (m + 1) := fun i _ => if i = 0 then 1 else 0
def resF : LinMap F2 (m + 1) (m + 1) := fun i j => if i = j ∧ i ≠ 0 then 1 else 0
def deltaF : LinMap F2 (m + 1) 1 := fun _ j => if j = 0 then 1 else 0
def alphaF : LinMap F2 1 0 := fun i => Fin.elim0 i

theorem iotaF_apply (u : Fin 1 → F2) :
    linApply (iotaF m) u = fun i => if i = 0 then u 0 else 0 := by
  funext i
  rw [linApply_apply]
  by_cases hi : i = 0 <;> simp [iotaF, hi]

theorem resF_apply (v : Fin (m + 1) → F2) :
    linApply (resF m) v = fun i => if i = 0 then 0 else v i := by
  funext i
  rw [linApply_apply]
  by_cases hi : i = 0
  · simp [resF, hi]
  · simp [resF, hi]

theorem deltaF_apply (w : Fin (m + 1) → F2) :
    linApply (deltaF m) w = fun _ => w 0 := by
  funext i
  rw [linApply_apply]
  simp [deltaF]

def lesF : DivisorCohomologyLES F2 where
  h0O := 1
  h0L := m + 1
  h0LD := m + 1
  h1O := 1
  h1L := 0
  iota := iotaF m
  res := resF m
  delta := deltaF m
  alpha := alphaF
  iota_inj := by
    intro u u' h
    rw [iotaF_apply, iotaF_apply] at h
    have := congrFun h 0
    simp at this
    funext j
    rw [Subsingleton.elim j 0]
    exact this
  exact_h0L := by
    intro v
    rw [resF_apply]
    constructor
    · intro h
      refine ⟨fun _ => v 0, ?_⟩
      rw [iotaF_apply]
      funext i
      by_cases hi : i = 0
      · subst hi; simp
      · have := congrFun h i
        simp only [hi, if_false] at this
        simp [hi, this]
    · rintro ⟨u, rfl⟩
      rw [iotaF_apply]
      funext i
      by_cases hi : i = 0 <;> simp [hi]
  exact_h0LD := by
    intro w
    rw [deltaF_apply]
    constructor
    · intro h
      have h0 : w 0 = 0 := congrFun h 0
      refine ⟨w, ?_⟩
      rw [resF_apply]
      funext i
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · simp [hi]
    · rintro ⟨v, rfl⟩
      rw [resF_apply]
      funext i
      simp
  exact_h1O := by
    intro x
    constructor
    · intro _
      refine ⟨fun _ => x 0, ?_⟩
      rw [deltaF_apply]
      funext i
      rw [Subsingleton.elim i 0]
    · intro _
      funext i
      exact Fin.elim0 i

end f2

theorem binom_eq : ∀ n k : Nat, binom n k = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by rw [binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]

theorem P_eq (n' e' u : Nat) : hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + u) =
    (u + n' + 2 + e' + 1).choose (n' + 2) - (u + n' + 2).choose (n' + 2) := by
  unfold hypHilbPoly
  rw [binom_eq, binom_eq, show n' + 1 + 1 = n' + 2 by omega, show e' + 1 + u + (n' + 1) + 1 = u + n' + 2 + e' + 1 by omega,
    show u + n' + 2 + e' + 1 - (e' + 1) = u + n' + 2 by omega]

theorem incr (n' e' u : Nat) :
    hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + u) + (u + n' + 2 + e').choose n' ≤
      hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + (u + 1)) := by
  rw [P_eq, P_eq, show u + 1 + n' + 2 + e' + 1 = (u + n' + 2 + e' + 1) + 1 by omega,
    show u + 1 + n' + 2 = (u + n' + 2) + 1 by omega]
  have h1 := Nat.choose_succ_succ' (u + n' + 2 + e' + 1) (n' + 1)
  have h2 := Nat.choose_succ_succ' (u + n' + 2) (n' + 1)
  have h3 := Nat.choose_succ_succ' (u + n' + 2 + e') n'
  have m1 : (u + n' + 2).choose (n' + 2) ≤ (u + n' + 2 + e' + 1).choose (n' + 2) :=
    Nat.choose_le_choose _ (by omega)
  have m2 : (u + n' + 2).choose (n' + 1) ≤ (u + n' + 2 + e').choose (n' + 1) :=
    Nat.choose_le_choose _ (by omega)
  rw [show n' + 1 + 1 = n' + 2 by omega] at h1 h2
  omega

theorem Qmono (n' e' : Nat) : StrictMono (fun u => hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + u)) := by
  apply strictMono_nat_of_lt_succ
  intro u
  have := incr n' e' u
  have hp : 0 < (u + n' + 2 + e').choose n' := Nat.choose_pos (by omega)
  show hypHilbPoly _ _ (e' + 1 + u) < hypHilbPoly _ _ (e' + 1 + (u + 1))
  omega

theorem Dlt (n' e' m1 m2 w : Nat) (h : m1 < m2) (hw : m2 ≤ w) :
    hypDivHilbPoly (n' + 1) (e' + 1) m1 (e' + 1 + w) <
      hypDivHilbPoly (n' + 1) (e' + 1) m2 (e' + 1 + w) := by
  unfold hypDivHilbPoly
  rw [show e' + 1 + w - m1 = e' + 1 + (w - m1) by omega,
    show e' + 1 + w - m2 = e' + 1 + (w - m2) by omega]
  have hQ := Qmono n' e'
  have a1 : hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + (w - m2)) <
      hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + (w - m1)) := hQ (by omega)
  have a2 : hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + (w - m1)) ≤
      hypHilbPoly (n' + 1) (e' + 1) (e' + 1 + w) := hQ.monotone (by omega)
  omega

theorem part5a (n e m1 m2 : Nat) (hn : 1 ≤ n) (he : 1 ≤ e) :
    (∃ T : Nat, ∀ t : Nat, T ≤ t → hypDivHilbPoly n e m1 t = hypDivHilbPoly n e m2 t) →
      m1 = m2 := by
  rintro ⟨T, hT⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h := hT (e' + 1 + (T + m1 + m2)) (by omega)
  rcases lt_trichotomy m1 m2 with h1 | h1 | h1
  · have := Dlt n' e' m1 m2 (T + m1 + m2) h1 (by omega); omega
  · exact h1
  · have := Dlt n' e' m2 m1 (T + m1 + m2) h1 (by omega); omega

theorem part5b (n e m m' : Nat) (pK : Nat → Nat) (hn : 2 ≤ n) (he : 1 ≤ e) :
    (∃ C T1 : Nat, ∀ t : Nat, T1 ≤ t → pK t ≤ C * (t + 1) ^ (n - 2)) →
    (∃ T0 : Nat, ∀ t : Nat, T0 ≤ t → hypDivHilbPoly n e m' t + pK t = hypDivHilbPoly n e m t) →
    m' = m ∧ ∃ T2 : Nat, ∀ t : Nat, T2 ≤ t → pK t = 0 := by
  rintro ⟨C, T1, hC⟩ ⟨T0, hT⟩
  obtain ⟨n'', rfl⟩ : ∃ n'', n = n'' + 1 + 1 := ⟨n - 2, by omega⟩
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hmm : m' = m := by
    rcases lt_trichotomy m' m with h1 | h1 | h1
    · exfalso
      set Kc := (n'' + 1).factorial * C * (m + 1) ^ n'' with hKc
      set w := T0 + T1 + m + m' + Kc with hw
      set t := e' + 1 + w with ht
      have hT' := hT t (by omega)
      have hC' := hC t (by omega)
      rw [show n'' + 1 + 1 - 2 = n'' by omega] at hC'
      unfold hypDivHilbPoly at hT'
      rw [show t - m' = e' + 1 + (w - m') by omega, show t - m = e' + 1 + (w - m) by omega]
        at hT'
      have hQ := Qmono (n'' + 1) e'
      have i1 := incr (n'' + 1) e' (w - m)
      have i2 : hypHilbPoly (n'' + 1 + 1) (e' + 1) (e' + 1 + (w - m + 1)) ≤
          hypHilbPoly (n'' + 1 + 1) (e' + 1) (e' + 1 + (w - m')) := hQ.monotone (by omega)
      have i3 : hypHilbPoly (n'' + 1 + 1) (e' + 1) (e' + 1 + (w - m')) ≤
          hypHilbPoly (n'' + 1 + 1) (e' + 1) t := hQ.monotone (by omega)
      have hB : (w - m + (n'' + 1) + 2 + e').choose (n'' + 1) ≤ pK t := by omega
      set S := w - m + e' + 3 with hS
      have hA : S ^ (n'' + 1) ≤ (n'' + 1).factorial * (w - m + (n'' + 1) + 2 + e').choose (n'' + 1) := by
        have a1 := Nat.pow_succ_le_ascFactorial S (n'' + 1)
        have a2 := Nat.ascFactorial_eq_factorial_mul_choose (w - m + e' + 2) (n'' + 1)
        rw [show w - m + e' + 2 + 1 = S by omega,
          show w - m + e' + 2 + (n'' + 1) = w - m + (n'' + 1) + 2 + e' by omega] at a2
        omega
      have hD : t + 1 ≤ (m + 1) * S := by
        have hmS : m ≤ m * S := Nat.le_mul_of_pos_right m (by omega)
        have : (m + 1) * S = m * S + S := by ring
        omega
      have hSpos : 0 < S ^ n'' := by positivity
      have chain : S ^ n'' * S ≤ S ^ n'' * Kc := by
        calc S ^ n'' * S = S ^ (n'' + 1) := by ring
          _ ≤ (n'' + 1).factorial * pK t := hA.trans (Nat.mul_le_mul_left _ hB)
          _ ≤ (n'' + 1).factorial * (C * (t + 1) ^ n'') := Nat.mul_le_mul_left _ hC'
          _ ≤ (n'' + 1).factorial * (C * ((m + 1) * S) ^ n'') :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _))
          _ = S ^ n'' * Kc := by rw [hKc, mul_pow]; ring
      have := Nat.le_of_mul_le_mul_left chain hSpos
      omega
    · exact h1
    · exfalso
      have h := hT (e' + 1 + (T0 + m + m')) (by omega)
      have := Dlt (n'' + 1) e' m m' (T0 + m + m') h1 (by omega)
      omega
  refine ⟨hmm, T0, fun t ht => ?_⟩
  have := hT t ht
  rw [hmm] at this
  omega

end OMA.S_mo_431908

open OMA.S_mo_431908 in
/-- Rank-nullity via Matrix.toLin' for the exact sequence, an explicit F2 sequence, integer checks on F1, and strict monotonicity / polynomial growth of binomial Hilbert polynomials. -/
theorem OMA.solution : type_of% @OMA.S_mo_431908.main := by
  refine ⟨fun K _ _ les => part1 les, ⟨rfl, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro m hm
    refine ⟨lesF m, rfl, rfl, rfl, rfl, rfl, by show m + 1 - 1 < m + 1; omega, ?_⟩
    intro h
    obtain ⟨u, hu⟩ := h (fun _ => 1)
    have := congrFun hu (0 : Fin (m + 1))
    change linApply (resF m) u 0 = 1 at this
    have k2 : linApply (resF m) u 0 = 0 := by
      have := congrFun (resF_apply m u) 0
      simpa using this
    exact zero_ne_one (k2.symm.trans this)
  · intro a b
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self a
    exact ⟨-r + a * b - b, by unfold f1Inter; linear_combination -hr⟩
  · rintro a b ⟨ha, hb⟩ h
    have h0 := h 0
    have h1 := h 1
    simp only [f1HilbPoly, f1Inter] at h0 h1
    norm_num at h0 h1
    have hab : a + b = 2 := by linarith
    have ha2 : a ≤ 2 := by linarith
    obtain rfl : b = 2 - a := by linarith
    interval_cases a <;> revert h0 <;> norm_num
  · intro t
    simp only [f1HilbPoly, f1Inter]
    norm_num <;> ring
  · intro K _ _ les f0 g0 hex
    have hz : les.h1O = 0 := by
      by_contra hne
      obtain ⟨u, hu⟩ := (hex (fun _ => 1)).1 (funext fun i => Fin.elim0 i)
      have := congrFun hu ⟨0, by omega⟩
      rw [linApply_apply] at this
      simp at this
    obtain ⟨-, -, -, h4⟩ := part1 les
    exact ⟨hz, h4 hz⟩
  · intro n e m1 m2 hn he _ _ h
    exact part5a n e m1 m2 hn he h
  · intro n e m m' pK hn he _ _ hC hT
    exact part5b n e m m' pK hn he hC hT
