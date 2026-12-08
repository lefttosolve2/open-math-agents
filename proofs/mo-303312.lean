import OMAStatements.S_mo_303312

open OMA.S_mo_303312

/-- The additive group of `A` with the norm `‖a‖ ^ (1/p)`. -/
def Tw (_p : ℕ) (A : Type) : Type := A

namespace Tw

variable {p : ℕ} {A : Type}

instance instAddCommGroup [AddCommGroup A] : AddCommGroup (Tw p A) :=
  inferInstanceAs (AddCommGroup A)

def toA [AddCommGroup A] (x : Tw p A) : A := x

def ofA [AddCommGroup A] (x : A) : Tw p A := x

section
variable [Fact p.Prime] [NormedCommRing A] [IsUltrametricDist A]

noncomputable def twNorm : AddGroupNorm (Tw p A) where
  toFun x := ‖toA x‖ ^ (1 / (p : ℝ))
  map_zero' := by
    have : (0 : ℝ) < 1 / (p : ℝ) := by
      have := (Fact.out : p.Prime).pos
      positivity
    show ‖(0 : A)‖ ^ (1 / (p : ℝ)) = 0
    rw [norm_zero]
    exact Real.zero_rpow this.ne'
  add_le' x y := by
    have hp : (0 : ℝ) < 1 / (p : ℝ) := by
      have := (Fact.out : p.Prime).pos
      positivity
    have h1 : ‖toA (x + y)‖ ≤ max ‖toA x‖ ‖toA y‖ :=
      IsUltrametricDist.norm_add_le_max (toA x) (toA y)
    calc ‖toA (x + y)‖ ^ (1 / (p : ℝ)) ≤ (max ‖toA x‖ ‖toA y‖) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
      _ ≤ ‖toA x‖ ^ (1 / (p : ℝ)) + ‖toA y‖ ^ (1 / (p : ℝ)) := by
          rcases le_total ‖toA x‖ ‖toA y‖ with h | h
          · rw [max_eq_right h]
            have := Real.rpow_nonneg (norm_nonneg (toA x)) (1 / (p : ℝ))
            linarith
          · rw [max_eq_left h]
            have := Real.rpow_nonneg (norm_nonneg (toA y)) (1 / (p : ℝ))
            linarith
  neg' x := by
    show ‖toA (-x)‖ ^ (1 / (p : ℝ)) = ‖toA x‖ ^ (1 / (p : ℝ))
    have : toA (-x) = -toA x := rfl
    rw [this, norm_neg]
  eq_zero_of_map_eq_zero' x hx := by
    have hp : (1 / (p : ℝ)) ≠ 0 := by
      have := (Fact.out : p.Prime).pos
      positivity
    have h0 : ‖toA x‖ = 0 := by
      have h2 := Real.rpow_nonneg (norm_nonneg (toA x)) (1 / (p : ℝ))
      rcases (Real.rpow_eq_zero (norm_nonneg _) hp).1 hx with h
      exact h
    exact norm_eq_zero.1 h0

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (Tw p A) :=
  AddGroupNorm.toNormedAddCommGroup twNorm

theorem norm_def (x : Tw p A) : ‖x‖ = ‖toA x‖ ^ (1 / (p : ℝ)) := rfl


theorem dist_def (x y : Tw p A) : dist x y = ‖toA (x - y)‖ ^ (1 / (p : ℝ)) := by
  rw [dist_eq_norm]; rfl

theorem pos_r : (0 : ℝ) < 1 / (p : ℝ) := by
  have := (Fact.out : p.Prime).pos
  positivity

theorem rpow_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / (p : ℝ)) < y ^ (1 / (p : ℝ)) ↔ x < y :=
  Real.rpow_lt_rpow_iff hx hy pos_r

theorem completeSpace [CompleteSpace A] : CompleteSpace (Tw p A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hA : CauchySeq (fun n => toA (u n)) := by
    rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ (1 / (p : ℝ))) (Real.rpow_pos_of_pos hε _)
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [dist_def] at this
    have h2 : ‖toA (u n - u N)‖ < ε :=
      (rpow_lt_iff (norm_nonneg _) hε.le).1 this
    rw [dist_eq_norm]
    exact h2
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hA
  refine ⟨ofA l, ?_⟩
  rw [Metric.tendsto_atTop] at hl ⊢
  intro ε hε
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨N, hN⟩ := hl (ε ^ p) (pow_pos hε _)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1
  rw [dist_def]
  have h3 : ‖toA (u n - ofA l)‖ ^ (1 / (p : ℝ)) < (ε ^ p) ^ (1 / (p : ℝ)) :=
    (rpow_lt_iff (norm_nonneg _) (pow_nonneg hε.le _)).2 h1
  have h4 : (ε ^ p) ^ (1 / (p : ℝ)) = ε := by
    rw [one_div]; exact Real.pow_rpow_inv_natCast hε.le hp
  rw [h4] at h3
  exact h3


end

section
variable {K : Type} [NontriviallyNormedField K] [CharP K p] [Fact p.Prime] [AddCommGroup A]
  [Module K A]

instance instModule : Module K (Tw p A) :=
  Module.compHom A (frobenius K p)

theorem smul_def (c : K) (x : Tw p A) :
    c • x = ofA ((c ^ p) • toA x) := rfl

end

section
variable {K : Type} [NontriviallyNormedField K] [CharP K p] [Fact p.Prime] [NormedCommRing A]
  [NormedAlgebra K A] [IsUltrametricDist A]

noncomputable instance instNormedSpace : NormedSpace K (Tw p A) where
  norm_smul_le c x := by
    rw [smul_def, norm_def, norm_def]
    show ‖(c ^ p) • toA x‖ ^ (1 / (p : ℝ)) ≤ ‖c‖ * ‖toA x‖ ^ (1 / (p : ℝ))
    have hp : (0 : ℝ) < 1 / (p : ℝ) := pos_r
    have h1 : ‖(c ^ p) • toA x‖ ≤ ‖c‖ ^ p * ‖toA x‖ := by
      calc ‖(c ^ p) • toA x‖ ≤ ‖c ^ p‖ * ‖toA x‖ := norm_smul_le _ _
        _ = ‖c‖ ^ p * ‖toA x‖ := by rw [norm_pow]
    have h2 : ‖(c ^ p) • toA x‖ ^ (1 / (p : ℝ)) ≤
        (‖c‖ ^ p * ‖toA x‖) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
    rw [Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)] at h2
    have h4 : (‖c‖ ^ p) ^ (1 / (p : ℝ)) = ‖c‖ := by
      rw [one_div]; exact Real.pow_rpow_inv_natCast (norm_nonneg _) (Fact.out : p.Prime).ne_zero
    rw [h4] at h2
    exact h2

end
end Tw

namespace Tw

variable {p : ℕ} {A : Type} {K : Type} [NontriviallyNormedField K] [Fact p.Prime]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CharP A p] [CharP K p]

/-- Frobenius as a `K`-linear map `A → Tw p A`. -/
noncomputable def frobLin : A →ₗ[K] Tw p A where
  toFun a := ofA (a ^ p)
  map_add' a b := by
    show ofA ((a + b) ^ p) = ofA (a ^ p) + ofA (b ^ p)
    rw [add_pow_char]
    rfl
  map_smul' c a := by
    show ofA ((c • a) ^ p) = c • ofA (a ^ p)
    rw [smul_def, smul_pow]
    rfl

omit [IsUltrametricDist A] in
theorem frobLin_apply (a : A) : toA (frobLin (K := K) (p := p) a) = a ^ p := rfl

noncomputable def frobCLM : A →L[K] Tw p A :=
  LinearMap.mkContinuous frobLin 1 (fun a => by
    rw [norm_def, one_mul, frobLin_apply]
    have hp : (0 : ℝ) < 1 / (p : ℝ) := pos_r
    have h1 : ‖a ^ p‖ ≤ ‖a‖ ^ p := norm_pow_le' a (Fact.out : p.Prime).pos
    calc ‖a ^ p‖ ^ (1 / (p : ℝ)) ≤ (‖a‖ ^ p) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
      _ = ‖a‖ := by
          rw [one_div]
          exact Real.pow_rpow_inv_natCast (norm_nonneg _) (Fact.out : p.Prime).ne_zero)

theorem frobCLM_apply (a : A) : toA (frobCLM (K := K) (p := p) a) = a ^ p := rfl

include K in
theorem exists_base [CompleteSpace A] [PerfectRing A p] [Nontrivial A] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : A, ‖a‖ ^ p ≤ C ^ p * ‖a ^ p‖ := by
  have : CompleteSpace (Tw p A) := completeSpace
  have hsurj : Function.Surjective (frobCLM (K := K) (p := p) (A := A)) := by
    intro y
    obtain ⟨x, hx⟩ := (PerfectRing.bijective_frobenius (R := A) (p := p)).2 (toA y)
    exact ⟨x, by
      show ofA (x ^ p) = y
      exact hx⟩
  obtain ⟨C0, hC0, hC⟩ := (frobCLM (K := K) (p := p) (A := A)).exists_preimage_norm_le hsurj
  refine ⟨max C0 1, le_max_right _ _, fun a => ?_⟩
  obtain ⟨x, hx, hxn⟩ := hC (ofA (a ^ p))
  have hxa : x = a := by
    have h1 : x ^ p = a ^ p := congrArg toA hx
    exact (PerfectRing.bijective_frobenius (R := A) (p := p)).1 h1
  rw [hxa, norm_def] at hxn
  have hp : (0 : ℝ) < 1 / (p : ℝ) := pos_r
  have h2 : ‖a‖ ^ p ≤ (C0 * ‖a ^ p‖ ^ (1 / (p : ℝ))) ^ p :=
    pow_le_pow_left₀ (norm_nonneg _) hxn _
  have h3 : (C0 * ‖a ^ p‖ ^ (1 / (p : ℝ))) ^ p = C0 ^ p * ‖a ^ p‖ := by
    rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (Fact.out : p.Prime).ne_zero]
  rw [h3] at h2
  calc ‖a‖ ^ p ≤ C0 ^ p * ‖a ^ p‖ := h2
    _ ≤ (max C0 1) ^ p * ‖a ^ p‖ := by
        gcongr
        exact le_max_left _ _

end Tw

theorem iter_bound {p : ℕ} (hp : 2 ≤ p) {A : Type} [NormedCommRing A] (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ a : A, ‖a‖ ^ p ≤ C ^ p * ‖a ^ p‖) :
    ∀ n : ℕ, ∀ a : A, ‖a‖ ^ (p ^ n) ≤ C ^ (2 * p ^ n) * ‖a ^ (p ^ n)‖ := by
  intro n
  induction n with
  | zero =>
    intro a
    simp only [pow_zero, pow_one, mul_one]
    have : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
    have h0 : 0 ≤ ‖a‖ := norm_nonneg _
    nlinarith
  | succ n ih =>
    intro a
    have hq : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    have e1 : ‖a‖ ^ (p ^ (n + 1)) = (‖a‖ ^ p) ^ (p ^ n) := by
      rw [← pow_mul, pow_succ, mul_comm]
    have e2 : a ^ (p ^ (n + 1)) = (a ^ p) ^ (p ^ n) := by
      rw [← pow_mul, pow_succ, mul_comm]
    have s1 : (‖a‖ ^ p) ^ (p ^ n) ≤ (C ^ p * ‖a ^ p‖) ^ (p ^ n) :=
      pow_le_pow_left₀ (by positivity) (h a) _
    have s2 : ‖a ^ p‖ ^ (p ^ n) ≤ C ^ (2 * p ^ n) * ‖(a ^ p) ^ (p ^ n)‖ := ih (a ^ p)
    have hC0 : 0 ≤ C := by linarith
    have s3 : C ^ (p * p ^ n) * C ^ (2 * p ^ n) ≤ C ^ (2 * p ^ (n + 1)) := by
      rw [← pow_add]
      apply pow_le_pow_right₀ hC
      rw [pow_succ]
      nlinarith
    rw [e1, e2]
    calc (‖a‖ ^ p) ^ (p ^ n) ≤ (C ^ p * ‖a ^ p‖) ^ (p ^ n) := s1
      _ = C ^ (p * p ^ n) * ‖a ^ p‖ ^ (p ^ n) := by rw [mul_pow, ← pow_mul]
      _ ≤ C ^ (p * p ^ n) * (C ^ (2 * p ^ n) * ‖(a ^ p) ^ (p ^ n)‖) := by gcongr
      _ = (C ^ (p * p ^ n) * C ^ (2 * p ^ n)) * ‖(a ^ p) ^ (p ^ n)‖ := by ring
      _ ≤ C ^ (2 * p ^ (n + 1)) * ‖(a ^ p) ^ (p ^ n)‖ := by gcongr

theorem bounded_of_iter {p : ℕ} (hp : 2 ≤ p) {A : Type} [NormedCommRing A] (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ n : ℕ, ∀ a : A, ‖a‖ ^ (p ^ n) ≤ C ^ (2 * p ^ n) * ‖a ^ (p ^ n)‖)
    (a : A) (M : ℝ) (hM : ∀ n : ℕ, ‖a ^ n‖ ≤ M) : ‖a‖ ≤ C ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hD : 0 < C ^ 2 := by positivity
  set r : ℝ := ‖a‖ / C ^ 2 with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ hD]; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M hr1
  have hkp : k ≤ p ^ k := (Nat.lt_pow_self (by omega)).le
  have h1 : r ^ k ≤ r ^ (p ^ k) := pow_le_pow_right₀ hr1.le hkp
  have h2 : r ^ (p ^ k) ≤ M := by
    have := h k a
    have h3 : ‖a ^ (p ^ k)‖ ≤ M := hM _
    have h4 : (‖a‖) ^ (p ^ k) ≤ (C ^ 2) ^ (p ^ k) * M := by
      calc ‖a‖ ^ (p ^ k) ≤ C ^ (2 * p ^ k) * ‖a ^ (p ^ k)‖ := this
        _ ≤ C ^ (2 * p ^ k) * M := by gcongr
        _ = (C ^ 2) ^ (p ^ k) * M := by rw [← pow_mul]
    rw [hr, div_pow, div_le_iff₀ (by positivity), mul_comm M]
    exact h4
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_303312.main := by
  intro p _ K A _ _ _ _ _ _ _
  by_cases hs : Subsingleton A
  · refine ⟨0, fun a _ => ?_⟩
    rw [Subsingleton.elim a 0, norm_zero]
  · have hn : Nontrivial A := not_subsingleton_iff_nontrivial.1 hs
    have hK : CharP K p :=
      ⟨fun x => by
        rw [← map_eq_zero_iff (algebraMap K A) (algebraMap K A).injective, map_natCast]
        exact CharP.cast_eq_zero_iff A p x⟩
    obtain ⟨C, hC1, hC⟩ := Tw.exists_base (p := p) (A := A) (K := K)
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    refine ⟨C ^ 2, fun a ⟨M, hM⟩ => ?_⟩
    exact bounded_of_iter hp2 C hC1 (iter_bound hp2 C hC1 hC) a M hM
