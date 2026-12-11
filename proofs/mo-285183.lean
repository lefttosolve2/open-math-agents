import OMAStatements.S_mo_285183
import Mathlib

-- Problem: mo-285183
-- Upstream: https://mathoverflow.net/questions/285183
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_285183
open S_mo_285183
open scoped BigOperators

private theorem mk_eq (z w : ℂ) :
    ellMk z = ellMk w ↔ GaussianLattice (z - w) :=
  Quotient.eq

private def ellNeg : EllCurve → EllCurve :=
  Quotient.lift (fun z => ellMk (-z)) (by
    intro z w h
    change GaussianLattice (z - w) at h
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
    apply (mk_eq _ _).2
    refine ⟨⟨-m, ?_⟩, ⟨-n, ?_⟩⟩ <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Int.cast_neg] at * <;> linarith)

local instance : AddCommGroup EllCurve where
  add := ellAdd
  zero := ellZero
  neg := ellNeg
  nsmul := ellNsmul
  zsmul := fun n x => match n with
    | Int.ofNat m => ellNsmul m x
    | Int.negSucc m => ellNeg (ellNsmul (m+1) x)
  add_assoc := by
    intro x y z
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    induction z using Quotient.inductionOn
    change ellMk ((_ + _) + _) = ellMk (_ + (_ + _))
    rw [add_assoc]
  add_comm := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    change ellMk (_ + _) = ellMk (_ + _)
    rw [add_comm]
  zero_add := by
    intro x
    induction x using Quotient.inductionOn
    change ellMk (0 + _) = ellMk _
    rw [zero_add]
  add_zero := by
    intro x
    induction x using Quotient.inductionOn
    change ellMk (_ + 0) = ellMk _
    rw [add_zero]
  neg_add_cancel := by
    intro x
    induction x using Quotient.inductionOn
    change ellMk (-_ + _) = ellMk 0
    rw [neg_add_cancel]
  nsmul_zero := by intro x; rfl
  nsmul_succ := by intro n x; rfl

private theorem mk_add (z w : ℂ) : ellMk (z + w) = ellMk z + ellMk w := rfl

private theorem nsmul_mk (N : ℕ) (z : ℂ) :
    ellNsmul N (ellMk z) = ellMk ((N : ℂ) * z) := by
  induction N with
  | zero => simp [ellNsmul, ellZero]
  | succ N ih =>
    rw [ellNsmul, ih]
    change ellMk ((N : ℂ) * z + z) = ellMk (((N + 1 : ℕ) : ℂ) * z)
    push_cast
    congr 1
    ring

private theorem free_pack {G X : Type} [AddGroup G] [Infinite G]
    (x₀ : X) (act : G → X → X) (ha : FreeAddAction G X act) :
    Function.Injective (actionGraph act) ∧
      (∀ x y : X, OrbitRel act x y ↔
        ∃ p : G × X, actionGraph act p = (x, y)) ∧
      (∀ x : X, Function.Bijective
        (fun n : G => (⟨act n x, ⟨n, rfl⟩⟩ : {y : X // OrbitRel act x y}))) ∧
      DiagonalNotQuasiCompact G X := by
  obtain ⟨hz, hadd, hfree⟩ := ha
  have hinj (x : X) : Function.Injective (fun g : G => act g x) := by
    intro g h heq
    change act g x = act h x at heq
    have hgh : -h + g = 0 := hfree _ x (by
      rw [hadd, heq, ← hadd, neg_add_cancel, hz])
    have hh := congrArg (fun k : G => h + k) hgh
    simpa [← add_assoc] using hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨g,x⟩ ⟨h,y⟩ e
    have ex : x = y := congrArg Prod.fst e
    subst y
    exact Prod.ext (hinj x (congrArg Prod.snd e)) rfl
  · intro x y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(g,x), rfl⟩
    · rintro ⟨⟨g,z⟩, e⟩
      have ez : z = x := congrArg Prod.fst e
      subst z
      exact ⟨g, congrArg Prod.snd e⟩
  · intro x
    constructor
    · intro g h e
      exact hinj x (congrArg Subtype.val e)
    · rintro ⟨y,g, rfl⟩
      exact ⟨g, rfl⟩
  · intro s
    obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset s
    exact ⟨(g,x₀), hg⟩

private theorem aff_free : FreeAddAction ℤ ℂ affTranslate := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; simp [affTranslate]
  · intro g h x; simp only [affTranslate, Int.cast_add]; ring
  · intro g x e
    have hg : (g : ℂ) = 0 := by
      unfold affTranslate at e
      linear_combination e
    exact_mod_cast hg

private theorem irrational_times_int (x : ℝ) (hx : Irrational x)
    (g : ℤ) (h : ∃ m : ℤ, (g : ℝ) * x = m) : g = 0 := by
  by_contra hg
  have hi : Irrational ((g : ℝ) * x) := irrational_intCast_mul_iff.2 ⟨hg, hx⟩
  obtain ⟨m, hm⟩ := h
  exact hi.ne_int m hm

private theorem sqrt2_free : FreeAddAction ℤ EllCurve ellSqrt2Action := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold ellSqrt2Action
    rw [Int.cast_zero, zero_mul]
    exact add_zero x
  · intro g h x
    change x + ellMk (((g+h : ℤ) : ℂ) * _) =
      x + ellMk ((h : ℂ) * _) + ellMk ((g : ℂ) * _)
    rw [Int.cast_add, add_mul, mk_add]
    abel
  · intro g x e
    change x + ellMk ((g : ℂ) * (Real.sqrt 2 : ℂ)) = x at e
    have h : ellMk ((g : ℂ) * (Real.sqrt 2 : ℂ)) = ellMk 0 :=
      add_left_cancel (e.trans (add_zero x).symm)
    have hl := (mk_eq _ _).1 h
    apply irrational_times_int _ irrational_sqrt_two g
    simpa [GaussianLattice, Complex.mul_re, Complex.mul_im] using hl.1

private theorem z2_free : FreeAddAction (ℤ × ℤ) EllCurve ellZ2Action := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [ellZ2Action, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, zero_add]
    exact add_zero x
  · rintro ⟨g₁,g₂⟩ ⟨h₁,h₂⟩ x
    change x + ellMk ((((g₁+h₁ : ℤ) : ℂ) * (Real.sqrt 2 : ℂ)) +
      ((g₂+h₂ : ℤ) : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I) =
      x + ellMk ((h₁ : ℂ) * (Real.sqrt 2 : ℂ) + (h₂ : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I) +
      ellMk ((g₁ : ℂ) * (Real.sqrt 2 : ℂ) + (g₂ : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I)
    rw [add_assoc, ← mk_add]
    congr 2
    push_cast
    ring
  · rintro ⟨g₁,g₂⟩ x e
    change x + ellMk ((g₁ : ℂ) * (Real.sqrt 2 : ℂ) +
      (g₂ : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I) = x at e
    have h : ellMk ((g₁ : ℂ) * (Real.sqrt 2 : ℂ) +
      (g₂ : ℂ) * (Real.sqrt 3 : ℂ) * Complex.I) = ellMk 0 :=
      add_left_cancel (e.trans (add_zero x).symm)
    have hl := (mk_eq _ _).1 h
    apply Prod.ext
    · apply irrational_times_int _ irrational_sqrt_two g₁
      simpa [Complex.mul_re, Complex.mul_im] using hl.1
    · apply irrational_times_int _ (show Irrational (Real.sqrt 3) from
        Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)) g₂
      simpa [Complex.mul_re, Complex.mul_im] using hl.2


private theorem coord_inj (j k : Fin 2)
    (h : ∃ m : ℤ, (j.val : ℝ) / 2 - (k.val : ℝ) / 2 = m) : j = k := by
  obtain ⟨m, hm⟩ := h
  have hreal : (j.val : ℝ) - (k.val : ℝ) = 2 * (m : ℝ) := by linarith
  have hint : (j.val : ℤ) - (k.val : ℤ) = 2 * m := by exact_mod_cast hreal
  apply Fin.ext
  have hj := j.isLt
  have hk := k.isLt
  omega

private noncomputable def halfPoint (jk : Fin 2 × Fin 2) : EllCurve :=
  ellMk (((jk.1.val : ℂ) / 2) + ((jk.2.val : ℂ) / 2) * Complex.I)

private theorem half_inj : Function.Injective halfPoint := by
  rintro ⟨j,k⟩ ⟨j',k'⟩ h
  apply Prod.ext
  · apply coord_inj
    have hl := (mk_eq _ _).1 h
    simpa [halfPoint, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im] using hl.1
  · apply coord_inj
    have hl := (mk_eq _ _).1 h
    simpa [halfPoint, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im] using hl.2

private theorem half_torsion :
    ∃ t : Fin 4 → EllCurve, Function.Injective t ∧
      ∀ i, ellNsmul 2 (t i) = ellZero := by
  refine ⟨halfPoint ∘ (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm,
    half_inj.comp (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm.injective, ?_⟩
  intro i
  let jk := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i
  change ellNsmul 2 (halfPoint jk) = ellMk 0
  rw [halfPoint, nsmul_mk]
  apply (mk_eq _ _).2
  norm_num
  have e : (2 : ℂ) * ((jk.1.val : ℂ) / 2 + (jk.2.val : ℂ) / 2 * Complex.I) =
    (jk.1.val : ℂ) + (jk.2.val : ℂ) * Complex.I := by ring
  rw [e]
  refine ⟨⟨jk.1.val, ?_⟩, ⟨jk.2.val, ?_⟩⟩ <;>
    simp [Complex.mul_re, Complex.mul_im]

private theorem finite_trans (S : Finset EllCurve) (a : EllCurve)
    (_ : S.Nonempty) (h : ∀ x ∈ S, ellAdd x a ∈ S) :
    ellNsmul S.card a = ellZero := by
  classical
  have hi : Function.Injective (fun x : EllCurve => x + a) := by
    intro x y e
    exact add_right_cancel e
  have hsub : S.image (fun x => x + a) ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h x hx
  have heq : S.image (fun x => x + a) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective S hi])
  have hsum : (∑ x ∈ S, (x + a)) = ∑ x ∈ S, x := by
    calc
      _ = ∑ x ∈ S.image (fun x => x + a), x := by
        rw [Finset.sum_image (fun _ _ _ _ e => hi e)]
      _ = _ := by rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_const] at hsum
  change S.card • a = (0 : EllCurve)
  exact add_left_cancel (hsum.trans (add_zero _).symm)

private theorem coord_mod (N : ℕ) (hN : 0 < N) (x : ℝ)
    (m : ℤ) (hm : (N : ℝ) * x = m) :
    ∃ j : Fin N, ∃ k : ℤ, x - (j.val : ℝ) / (N : ℝ) = k := by
  let r := m % (N : ℤ)
  have hp : (0 : ℤ) < N := by exact_mod_cast hN
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hp)
  have hrN : r < N := Int.emod_lt_of_pos _ hp
  have hrt : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hlt : r.toNat < N := by omega
  refine ⟨⟨r.toNat, hlt⟩, m / (N : ℤ), ?_⟩
  have he : (N : ℤ) * (m / (N : ℤ)) + r = m := Int.mul_ediv_add_emod m _
  have her := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at her
  have hrr : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hrt
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  change x - (r.toNat : ℝ) / (N : ℝ) = _
  field_simp
  linarith

private theorem torsion_coords (N : ℕ) (hN : 0 < N) (a : EllCurve)
    (ha : ellNsmul N a = ellZero) :
    ∃ (j k : Fin N),
      a = ellMk (((j.val : ℂ) / (N : ℂ)) + ((k.val : ℂ) / (N : ℂ)) * Complex.I) := by
  induction a using Quotient.inductionOn with
  | _ z =>
    change ellNsmul N (ellMk z) = ellMk 0 at ha
    rw [nsmul_mk] at ha
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (mk_eq _ _).1 ha
    simp [Complex.mul_re, Complex.mul_im] at hm hn
    obtain ⟨j, u, hu⟩ := coord_mod N hN z.re m hm
    obtain ⟨k, v, hv⟩ := coord_mod N hN z.im n hn
    refine ⟨j,k, (mk_eq _ _).2 ?_⟩
    refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩ <;>
      simp [Complex.div_natCast_re, Complex.div_natCast_im, Complex.mul_re,
        Complex.mul_im] <;> assumption

private theorem mobius_fixed (M : GL2C) :
    ∃ p : ℂ × ℂ, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ P1Eq p (mobiusVec M p) := by
  by_cases hc : M.c = 0
  · have ha : M.a ≠ 0 := by
      intro h
      apply M.det_ne_zero
      simp [hc,h]
    refine ⟨(1,0), Or.inl one_ne_zero, M.a, ha, ?_, ?_⟩ <;>
      simp [mobiusVec, hc]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
      ((M.d - M.a)^2 + 4 * M.c * M.b)
    let x : ℂ := (M.a - M.d + s) / (2 * M.c)
    have he : 2 * M.c * x - (M.a - M.d) = s := by
      dsimp [x]
      field_simp
      ring
    have hpoly : 4 * M.c *
        (M.c * x * x + (M.d - M.a) * x - M.b) = 0 := by
      linear_combination (2 * M.c * x - (M.a - M.d) + s) * he - hs
    have hx : M.c * x * x + (M.d - M.a) * x - M.b = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (by norm_num) hc)
    have hfirst : M.a * x + M.b = (M.c * x + M.d) * x := by
      linear_combination -hx
    have hne : M.c * x + M.d ≠ 0 := by
      intro h
      rw [h, zero_mul] at hfirst
      apply M.det_ne_zero
      linear_combination M.a * h - M.c * hfirst
    refine ⟨(x,1), Or.inr one_ne_zero, M.c * x + M.d, hne, ?_, ?_⟩
    · simpa [mobiusVec] using hfirst
    · simp [mobiusVec]

private def cross (p q : ℂ × ℂ) : ℂ := p.1 * q.2 - p.2 * q.1

private theorem cross_ne (p q : ℂ × ℂ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0)
    (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) (h : ¬ P1Eq p q) : cross p q ≠ 0 := by
  intro e
  apply h
  unfold cross at e
  rcases hp with hp | hp
  · have hq1 : q.1 ≠ 0 := by
      intro hq1
      rw [hq1, mul_zero, sub_zero] at e
      exact (hq.resolve_left (not_not_intro hq1)) ((mul_eq_zero.mp e).resolve_left hp)
    refine ⟨q.1 / p.1, div_ne_zero hq1 hp, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination e
  · have hq2 : q.2 ≠ 0 := by
      intro hq2
      rw [hq2, mul_zero, zero_sub, neg_eq_zero] at e
      exact (hq.resolve_right (not_not_intro hq2)) ((mul_eq_zero.mp e).resolve_left hp)
    refine ⟨q.2 / p.2, div_ne_zero hq2 hp, ?_, ?_⟩
    · field_simp
      linear_combination -e
    · field_simp

private theorem pair_eigen (M : GL2C) (p q : ℂ × ℂ) (l m : ℂ)
    (hc : cross p q ≠ 0)
    (hp1 : (mobiusVec M p).1 = l * p.1)
    (hp2 : (mobiusVec M p).2 = l * p.2)
    (hq1 : (mobiusVec M q).1 = m * q.1)
    (hq2 : (mobiusVec M q).2 = m * q.2) :
    l * m = M.a * M.d - M.b * M.c := by
  have hd : cross (mobiusVec M p) (mobiusVec M q) =
      (M.a * M.d - M.b * M.c) * cross p q := by
    simp only [cross, mobiusVec]
    ring
  unfold cross at hd
  rw [hp1, hp2, hq1, hq2] at hd
  have h : (l * m - (M.a * M.d - M.b * M.c)) * cross p q = 0 := by
    unfold cross
    linear_combination hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc)

private theorem three_fixed (M : GL2C) (p₁ p₂ p₃ : ℂ × ℂ)
    (hp₁ : p₁.1 ≠ 0 ∨ p₁.2 ≠ 0)
    (hp₂ : p₂.1 ≠ 0 ∨ p₂.2 ≠ 0)
    (hp₃ : p₃.1 ≠ 0 ∨ p₃.2 ≠ 0)
    (h12 : ¬ P1Eq p₁ p₂) (h13 : ¬ P1Eq p₁ p₃) (h23 : ¬ P1Eq p₂ p₃)
    (he₁ : P1Eq p₁ (mobiusVec M p₁))
    (he₂ : P1Eq p₂ (mobiusVec M p₂))
    (he₃ : P1Eq p₃ (mobiusVec M p₃)) :
    ∀ p : ℂ × ℂ, (p.1 ≠ 0 ∨ p.2 ≠ 0) → P1Eq p (mobiusVec M p) := by
  obtain ⟨l, hl, h1a, h1b⟩ := he₁
  obtain ⟨m, _, h2a, h2b⟩ := he₂
  obtain ⟨n, hn, h3a, h3b⟩ := he₃
  have hc12 := cross_ne p₁ p₂ hp₁ hp₂ h12
  have hc13 := cross_ne p₁ p₃ hp₁ hp₃ h13
  have hc23 := cross_ne p₂ p₃ hp₂ hp₃ h23
  have e13 := pair_eigen M p₁ p₃ l n hc13 h1a h1b h3a h3b
  have e23 := pair_eigen M p₂ p₃ m n hc23 h2a h2b h3a h3b
  have elm : l = m := mul_right_cancel₀ hn (e13.trans e23.symm)
  rw [← elm] at h2a h2b
  simp only [mobiusVec] at h1a h1b h2a h2b
  have ha : (M.a - l) * cross p₁ p₂ = 0 := by
    unfold cross
    linear_combination p₂.2 * h1a - p₁.2 * h2a
  have hb : M.b * cross p₁ p₂ = 0 := by
    unfold cross
    linear_combination p₁.1 * h2a - p₂.1 * h1a
  have hc : M.c * cross p₁ p₂ = 0 := by
    unfold cross
    linear_combination p₂.2 * h1b - p₁.2 * h2b
  have hd : (M.d - l) * cross p₁ p₂ = 0 := by
    unfold cross
    linear_combination p₁.1 * h2b - p₂.1 * h1b
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hc12)
  have eb := (mul_eq_zero.mp hb).resolve_right hc12
  have ec := (mul_eq_zero.mp hc).resolve_right hc12
  have ed := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hc12)
  intro p _
  refine ⟨l, hl, ?_, ?_⟩ <;> simp [mobiusVec, ea, eb, ec, ed]

end OMA.Aux_mo_285183

open OMA.S_mo_285183 OMA.Aux_mo_285183 in
theorem OMA.solution : type_of% @OMA.S_mo_285183.main := by
  have h1 := free_pack (0 : ℂ) affTranslate aff_free
  have h2 := free_pack ellZero ellSqrt2Action sqrt2_free
  have h3 := free_pack ellZero ellZ2Action z2_free
  refine ⟨⟨aff_free, h1⟩, ⟨half_torsion, ?_, ?_⟩,
    ⟨sqrt2_free, h2⟩, ⟨z2_free, h3.1, h3.2.2.2⟩,
    mobius_fixed, three_fixed, finite_trans, torsion_coords⟩
  · intro z hz
    linear_combination hz / 2
  · intro z hz
    have hh : (z - 1) * (z + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inl (sub_eq_zero.mp hh)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hh)
