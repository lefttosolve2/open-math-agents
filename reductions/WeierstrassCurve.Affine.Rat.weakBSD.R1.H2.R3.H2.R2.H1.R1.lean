import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2
import Mathlib

/-!
Split the finiteness and bounded exponent of the 2-primary Tate-Shafarevich group
`Ш(E/ℚ)[2^∞]` into two independent hypotheses:
- H1: Finiteness of the 2-torsion subgroup `Ш(E/ℚ)[2]`.
- H2: Absence of a nontrivial 2-divisible sequence in `Ш(E/ℚ)` starting at a
  2-torsion element (no `ℚ₂/ℤ₂` subgroup).
From H1 we prove `Finite Ш(E/ℚ)[2^e]` for every `e : ℕ` by induction on `e` via
finite fibers of `x ↦ 2 • x`. Combining this with H2 via a Kőnig-lemma inverse-limit
argument on the finite layers `Ш[2^(n+1)] \ Ш[2^n]` yields a uniform exponent `e`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1

private lemma finite_pow_two_torsion {A : Type*} [AddCommGroup A]
    (h2 : Finite {x : A // (2 : ℕ) • x = 0}) :
    ∀ e : ℕ, Finite {x : A // (2 ^ e : ℕ) • x = 0} := by
  intro e
  induction e with
  | zero =>
    have : Subsingleton {x : A // (2 ^ 0 : ℕ) • x = 0} := by
      refine ⟨fun a b ↦ Subtype.ext ?_⟩
      have ha : a.1 = 0 := by simpa using a.2
      have hb : b.1 = 0 := by simpa using b.2
      rw [ha, hb]
    exact Finite.of_subsingleton
  | succ e ih =>
    let f : {x : A // (2 ^ (e + 1) : ℕ) • x = 0} → {y : A // (2 ^ e : ℕ) • y = 0} :=
      fun x ↦ ⟨(2 : ℕ) • x.1, by
        rw [← mul_nsmul', ← pow_succ]
        exact x.2⟩
    have hfib : ∀ y : {y : A // (2 ^ e : ℕ) • y = 0}, Finite (f ⁻¹' {y}) := by
      intro y
      by_cases hne : (f ⁻¹' {y}).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0' : (2 : ℕ) • x0.1 = y.1 := congrArg Subtype.val hx0
        let g : (f ⁻¹' {y}) → {z : A // (2 : ℕ) • z = 0} := fun x ↦
          ⟨x.1.1 - x0.1, by
            have hx' : (2 : ℕ) • x.1.1 = y.1 := congrArg Subtype.val x.2
            rw [nsmul_sub, hx', hx0', sub_self]⟩
        have hg : Function.Injective g := by
          intro a b hab
          have hval : a.1.1 - x0.1 = b.1.1 - x0.1 := congrArg Subtype.val hab
          exact Subtype.ext (Subtype.ext (sub_left_inj.mp hval))
        exact Finite.of_injective g hg
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]
        infer_instance
    have : Finite (Σ y, f ⁻¹' {y}) := @Finite.instSigma _ _ ih hfib
    refine Finite.of_injective (fun x ↦ (⟨f x, ⟨x, rfl⟩⟩ : Σ y, f ⁻¹' {y})) ?_
    intro a b hab
    exact congrArg (fun p : Σ y, f ⁻¹' {y} ↦ p.2.1) hab

private def Good {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) : Prop :=
  (2 ^ (n + 1) : ℕ) • x = 0 ∧ (2 ^ n : ℕ) • x ≠ 0 ∧
  ∀ k : ℕ, ∃ y : A, (2 ^ (n + k + 1) : ℕ) • y = 0 ∧ (2 ^ k : ℕ) • y = x

private lemma exists_good_zero {A : Type*} [AddCommGroup A]
    (h2 : Finite {x : A // (2 : ℕ) • x = 0})
    (hunb : ∀ e : ℕ, ∃ (x : A) (m : ℕ), (2 ^ m : ℕ) • x = 0 ∧ (2 ^ e : ℕ) • x ≠ 0) :
    ∃ x : A, Good 0 x := by
  classical
  let : Fintype {x : A // (2 : ℕ) • x = 0} := Fintype.ofFinite _
  by_contra hnone
  push Not at hnone
  have hbad : ∀ x : {x : A // (2 : ℕ) • x = 0}, x.1 ≠ 0 →
      ∃ k : ℕ, ∀ y : A, (2 ^ (k + 1) : ℕ) • y = 0 → (2 ^ k : ℕ) • y ≠ x.1 := by
    intro x hxne
    have h := hnone x.1
    unfold Good at h
    push Not at h
    have h' := h (by simpa using x.2) (by simpa using hxne)
    simpa using h'
  let kfun : {x : A // (2 : ℕ) • x = 0} → ℕ := fun x ↦
    if hx : x.1 ≠ 0 then Classical.choose (hbad x hx) else 0
  let K : ℕ := Finset.univ.sup kfun
  obtain ⟨z, m, hzm, hzK⟩ := hunb K
  have hex : ∃ r : ℕ, (2 ^ r : ℕ) • z = 0 := ⟨m, hzm⟩
  let r : ℕ := Nat.find hex
  have hr0 : (2 ^ r : ℕ) • z = 0 := Nat.find_spec hex
  have hKr : K < r := by
    by_contra hle
    push Not at hle
    have : (2 ^ K : ℕ) • z = 0 := by
      have hsplit : K = (K - r) + r := (Nat.sub_add_cancel hle).symm
      rw [hsplit, pow_add, mul_nsmul', hr0, nsmul_zero]
    exact hzK this
  have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le K) hKr
  have hrm1 : (2 ^ (r - 1) : ℕ) • z ≠ 0 := Nat.find_min hex (Nat.sub_lt hr_pos Nat.one_pos)
  let y : A := (2 ^ (r - 1 - K) : ℕ) • z
  have hy_ann : (2 ^ (K + 1) : ℕ) • y = 0 := by
    change (2 ^ (K + 1) : ℕ) • ((2 ^ (r - 1 - K) : ℕ) • z) = 0
    rw [← mul_nsmul', ← pow_add]
    have hadd : K + 1 + (r - 1 - K) = r := by omega
    rw [hadd]
    exact hr0
  let x0 : A := (2 ^ K : ℕ) • y
  have hx0_2 : (2 : ℕ) • x0 = 0 := by
    change (2 : ℕ) • ((2 ^ K : ℕ) • y) = 0
    rw [← mul_nsmul', ← pow_succ']
    exact hy_ann
  have hx0_ne : x0 ≠ 0 := by
    change (2 ^ K : ℕ) • ((2 ^ (r - 1 - K) : ℕ) • z) ≠ 0
    rw [← mul_nsmul', ← pow_add]
    have hadd : K + (r - 1 - K) = r - 1 := by omega
    rw [hadd]
    exact hrm1
  let xsub : {x : A // (2 : ℕ) • x = 0} := ⟨x0, hx0_2⟩
  have hk_le : kfun xsub ≤ K := Finset.le_sup (Finset.mem_univ xsub)
  have hkx : kfun xsub = Classical.choose (hbad xsub hx0_ne) := dif_pos hx0_ne
  set k := Classical.choose (hbad xsub hx0_ne)
  have hk_le' : k ≤ K := by rwa [← hkx]
  have hspec := Classical.choose_spec (hbad xsub hx0_ne)
  let y' : A := (2 ^ (K - k) : ℕ) • y
  have hy'_ann : (2 ^ (k + 1) : ℕ) • y' = 0 := by
    change (2 ^ (k + 1) : ℕ) • ((2 ^ (K - k) : ℕ) • y) = 0
    rw [← mul_nsmul', ← pow_add]
    have hadd : k + 1 + (K - k) = K + 1 := by omega
    rw [hadd]
    exact hy_ann
  have hy'_eq : (2 ^ k : ℕ) • y' = x0 := by
    change (2 ^ k : ℕ) • ((2 ^ (K - k) : ℕ) • y) = (2 ^ K : ℕ) • y
    rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hk_le']
  exact hspec y' hy'_ann hy'_eq

private lemma exists_good_step {A : Type*} [AddCommGroup A]
    (hfin : ∀ e : ℕ, Finite {x : A // (2 ^ e : ℕ) • x = 0})
    (n : ℕ) (x : A) (hx : Good n x) :
    ∃ y : A, Good (n + 1) y ∧ (2 : ℕ) • y = x := by
  classical
  let : Fintype {y : A // (2 ^ (n + 2) : ℕ) • y = 0} := Fintype.ofFinite _
  by_contra hnone
  push Not at hnone
  have hbad : ∀ y : {y : A // (2 ^ (n + 2) : ℕ) • y = 0}, (2 : ℕ) • y.1 = x →
      ∃ k : ℕ, ∀ w : A, (2 ^ (n + 1 + k + 1) : ℕ) • w = 0 → (2 ^ k : ℕ) • w ≠ y.1 := by
    intro y hy2
    have hy_ne : (2 ^ (n + 1) : ℕ) • y.1 ≠ 0 := by
      rw [pow_succ, mul_nsmul', hy2]
      exact hx.2.1
    have h := hnone y.1
    have hng : ¬ Good (n + 1) y.1 := fun hg ↦ h hg hy2
    unfold Good at hng
    push Not at hng
    exact hng y.2 hy_ne
  let kfun : {y : A // (2 ^ (n + 2) : ℕ) • y = 0} → ℕ := fun y ↦
    if hy : (2 : ℕ) • y.1 = x then Classical.choose (hbad y hy) else 0
  let K : ℕ := Finset.univ.sup kfun
  obtain ⟨w, hw_ann, hw_eq⟩ := hx.2.2 (K + 1)
  let y0 : A := (2 ^ K : ℕ) • w
  have hy0_2 : (2 : ℕ) • y0 = x := by
    change (2 : ℕ) • ((2 ^ K : ℕ) • w) = x
    rw [← mul_nsmul', ← pow_succ']
    exact hw_eq
  have hy0_ann : (2 ^ (n + 2) : ℕ) • y0 = 0 := by
    change (2 ^ (n + 2) : ℕ) • ((2 ^ K : ℕ) • w) = 0
    rw [← mul_nsmul', ← pow_add]
    have hadd : n + 2 + K = n + (K + 1) + 1 := by omega
    rw [hadd]
    exact hw_ann
  let ysub : {y : A // (2 ^ (n + 2) : ℕ) • y = 0} := ⟨y0, hy0_ann⟩
  have hk_le : kfun ysub ≤ K := Finset.le_sup (Finset.mem_univ ysub)
  have hky : kfun ysub = Classical.choose (hbad ysub hy0_2) := dif_pos hy0_2
  set k := Classical.choose (hbad ysub hy0_2)
  have hk_le' : k ≤ K := by rwa [← hky]
  have hspec := Classical.choose_spec (hbad ysub hy0_2)
  let w' : A := (2 ^ (K - k) : ℕ) • w
  have hw'_ann : (2 ^ (n + 1 + k + 1) : ℕ) • w' = 0 := by
    change (2 ^ (n + 1 + k + 1) : ℕ) • ((2 ^ (K - k) : ℕ) • w) = 0
    rw [← mul_nsmul', ← pow_add]
    have hadd : n + 1 + k + 1 + (K - k) = n + (K + 1) + 1 := by omega
    rw [hadd]
    exact hw_ann
  have hw'_eq : (2 ^ k : ℕ) • w' = y0 := by
    change (2 ^ k : ℕ) • ((2 ^ (K - k) : ℕ) • w) = (2 ^ K : ℕ) • w
    rw [← mul_nsmul', ← pow_add, Nat.add_sub_of_le hk_le']
  exact hspec w' hw'_ann hw'_eq

/-- Finiteness of the 2-torsion subgroup `Ш(E/ℚ)[2]`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Absence of a nontrivial 2-divisible sequence in `Ш(E/ℚ)` starting at a 2-torsion
element. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (f : ℕ → E.tateShafarevich),
    (∀ n : ℕ, (2 : ℕ) • f (n + 1) = f n) → (2 : ℕ) • f 0 = 0 → f 0 = 0

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H1 := by
  intro h1 h2 E hE
  have hfin : ∀ e : ℕ, Finite {x : E.tateShafarevich // (2 ^ e : ℕ) • x = 0} :=
    finite_pow_two_torsion (h1 E)
  suffices hexp : ∃ e : ℕ, ∀ (x : E.tateShafarevich) (m : ℕ),
      (2 ^ m : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0 by
    obtain ⟨e, he⟩ := hexp
    exact ⟨e, hfin e, he⟩
  by_contra hunb
  push Not at hunb
  obtain ⟨x0, hx0⟩ := exists_good_zero (h1 E) hunb
  let seq : ∀ n : ℕ, {x : E.tateShafarevich // Good n x} :=
    Nat.rec ⟨x0, hx0⟩ fun n prev ↦
      ⟨Classical.choose (exists_good_step hfin n prev.1 prev.2),
        (Classical.choose_spec (exists_good_step hfin n prev.1 prev.2)).1⟩
  let f : ℕ → E.tateShafarevich := fun n ↦ (seq n).1
  have hf_step : ∀ n : ℕ, (2 : ℕ) • f (n + 1) = f n := fun n ↦
    (Classical.choose_spec (exists_good_step hfin n (seq n).1 (seq n).2)).2
  have hf0_2 : (2 : ℕ) • f 0 = 0 := by simpa [f, seq] using hx0.1
  have hf0_ne : f 0 ≠ 0 := by simpa [f, seq] using hx0.2.1
  exact hf0_ne (h2 E f hf_step hf0_2)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R1
