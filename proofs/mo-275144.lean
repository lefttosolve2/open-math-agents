import OMAStatements.S_mo_275144
open OMA.S_mo_275144 Filter
open scoped Topology Classical

namespace OMA_Helpers

noncomputable section

def loExp (i k : ℕ) : ℕ := 2 * Nat.pair i k
def hiExp (i l : ℕ) : ℕ := 2 * Nat.pair i l + 1

def digit (a : ℕ) : ℤ := 4 ^ a

def small (a : ℕ) (n : ℤ) : Prop := -(a : ℤ) ≤ n ∧ n ≤ a

def code (a b : ℕ) (n : ℤ) : ℤ := digit b + (digit a + n)

theorem q0 (a : ℕ) : 2 * (a : ℤ) + 1 ≤ digit a := by
  induction a with
  | zero => norm_num [digit]
  | succ a ih =>
    rw [digit, pow_succ, ← digit, Nat.cast_succ]
    have ha : (0 : ℤ) ≤ a := by positivity
    linarith

theorem q1 {a b : ℕ} (h : a < b) : 4 * digit a ≤ digit b := by
  calc
    4 * digit a = digit (a + 1) := by simp [digit, pow_succ, mul_comm]
    _ ≤ digit b := pow_le_pow_right₀ (by norm_num) h

theorem q2 {a : ℕ} {n : ℤ} (h : small a n) :
    digit a < 2 * (digit a + n) ∧ digit a + n < 2 * digit a := by
  have ha := q0 a
  obtain ⟨hl, hr⟩ := h
  constructor <;> linarith

theorem q3 {a b : ℕ} {n : ℤ} (hab : a < b) (h : small a n) :
    digit b < code a b n ∧ code a b n < 2 * digit b := by
  have hd := q0 a
  have hn := q2 h
  have hg := q1 hab
  unfold code
  constructor <;> linarith

theorem q4 {a b c d : ℕ} {n m : ℤ}
    (hab : a < b) (hcd : c < d) (hn : small a n) (hm : small c m)
    (he : code a b n = code c d m) : a = c ∧ b = d ∧ n = m := by
  have h₁ := q3 hab hn
  have h₂ := q3 hcd hm
  have hb : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · have hgap := q1 h
      have hp := q0 b
      exfalso
      linarith [h₁.2, h₂.1]
    · exact h
    · have hgap := q1 h
      have hp := q0 d
      exfalso
      linarith [h₁.1, h₂.2]
  subst d
  have he' : digit a + n = digit c + m := by
    simpa [code] using he
  have h₃ := q2 hn
  have h₄ := q2 hm
  have ha : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · have hgap := q1 h
      exfalso
      linarith [h₃.2, h₄.1]
    · exact h
    · have hgap := q1 h
      exfalso
      linarith [h₃.1, h₄.2]
  subst c
  exact ⟨rfl, rfl, add_left_cancel he'⟩

inductive Mark : ℤ → Prop
  | zero : Mark 0
  | step (i k l : ℕ) {n : ℤ} (hab : loExp i k < hiExp i l)
      (hn : small (loExp i k) n) (hm : Mark n) :
      Mark (code (loExp i k) (hiExp i l) n)

theorem q5 {i j k l : ℕ} {n : ℤ}
    (hab : loExp i k < hiExp j l) (hn : small (loExp i k) n) :
    Mark (code (loExp i k) (hiExp j l) n) ↔ i = j ∧ Mark n := by
  constructor
  · intro hm
    generalize he : code (loExp i k) (hiExp j l) n = z at hm
    cases hm with
    | zero =>
      have h := (q3 hab hn).1
      have hd := q0 (hiExp j l)
      omega
    | step t r s htr hs hm =>
      obtain ⟨ha, hb, hr⟩ := q4 hab htr hn hs he
      have ha' : Nat.pair i k = Nat.pair t r := by unfold loExp at ha; omega
      have hb' : Nat.pair j l = Nat.pair t s := by unfold hiExp at hb; omega
      have hi := (Nat.pair_eq_pair.mp ha').1
      have hj := (Nat.pair_eq_pair.mp hb').1
      exact ⟨hi.trans hj.symm, hr ▸ hm⟩
  · rintro ⟨rfl, hm⟩
    exact Mark.step i k l hab hn hm

abbrev q6 := BoundedContinuousFunction ℕ ℂ
abbrev A : Type := ↥shiftCommutant

def q7 : Submodule ℂ q6 where
  carrier := {f | ∃ c : ℂ, ∀ᶠ n in atTop, f n = c}
  zero_mem' := ⟨0, Filter.Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    filter_upwards [hc, hd] with n hn hm
    change f n + g n = c + d
    rw [hn, hm]
  smul_mem' := by
    rintro z f ⟨c, hc⟩
    refine ⟨z * c, ?_⟩
    filter_upwards [hc] with n hn
    change z * f n = z * c
    rw [hn]

def q8 (f : q7) : ℂ := f.property.choose

theorem q9 (f : q7) {c : ℂ}
    (hc : ∀ᶠ n in atTop, (f : q6) n = c) : q8 f = c := by
  obtain ⟨n, hn, hm⟩ := (f.property.choose_spec.and hc).exists
  exact hn.symm.trans hm

def qa : q7 →ₗ[ℂ] ℂ where
  toFun := q8
  map_add' f g := by
    apply q9
    filter_upwards [f.property.choose_spec, g.property.choose_spec] with n hn hm
    change (f : q6) n + (g : q6) n = q8 f + q8 g
    rw [hn, hm]
    rfl
  map_smul' z f := by
    apply q9
    filter_upwards [f.property.choose_spec] with n hn
    change z * (f : q6) n = z * q8 f
    rw [hn]
    rfl

def qb : q7 →L[ℂ] ℂ :=
  qa.mkContinuous 1 (by
    intro f
    obtain ⟨n, hn⟩ := f.property.choose_spec.exists
    change ‖q8 f‖ ≤ 1 * ‖f‖
    change (f : q6) n = q8 f at hn
    rw [← hn, one_mul]
    exact (f : q6).norm_coe_le_norm n)

theorem qc : ∃ L : q6 →L[ℂ] ℂ, ∀ (f : q6) (c : ℂ),
    (∀ᶠ n in atTop, f n = c) → L f = c := by
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq q7 qb
  refine ⟨L, fun f c hc => ?_⟩
  let g : q7 := ⟨f, c, hc⟩
  calc
    L f = qb g := hL g
    _ = c := q9 g hc

def qd (f : BoundedSequences) (s : ℕ → ℤ) (n : ℤ) : q6 :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k => f (n + s k)) ‖f‖ (fun k => f.norm_coe_le_norm (n + s k))

theorem qe (f : BoundedSequences) (s : ℕ → ℤ) (n : ℤ) :
    ‖qd f s n‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun k => f.norm_coe_le_norm (n + s k))

def qf (L : q6 →L[ℂ] ℂ) (s : ℕ → ℤ) (f : BoundedSequences) :
    BoundedSequences :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => L (qd f s n)) (‖L‖ * ‖f‖) (fun n =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (qe f s n) (norm_nonneg _)))

def qg (L : q6 →L[ℂ] ℂ) (s : ℕ → ℤ) :
    BoundedSequences →L[ℂ] BoundedSequences :=
  LinearMap.mkContinuous
    { toFun := qf L s
      map_add' := by
        intro f g
        ext n
        change L (qd (f + g) s n) = L (qd f s n) + L (qd g s n)
        rw [← map_add]
        congr 1
      map_smul' := by
        intro z f
        ext n
        change L (qd (z • f) s n) = z • L (qd f s n)
        rw [← map_smul]
        congr 1 }
    ‖L‖ (fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun n =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (qe f s n) (norm_nonneg _))))

def qh (L : q6 →L[ℂ] ℂ) (s : ℕ → ℤ) : A := by
  refine ⟨qg L s, ?_⟩
  change qg L s ∈ Subalgebra.centralizer ℂ {bilateralShift}
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rw [Set.mem_singleton_iff.mp hg]
  ext f n
  change L (qd f s (n - 1)) = L (qd (bilateralShift f) s n)
  congr 1
  ext k
  change f ((n - 1) + s k) = f ((n + s k) - 1)
  congr 1
  omega

def qi : BoundedSequences := by
  classical
  exact BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if Mark n then 1 else 0) 1 (by intro n; split <;> simp)

theorem qj (n : ℤ) : qi n = if Mark n then 1 else 0 := by
  classical
  rfl

theorem qk : qi ≠ 0 := by
  intro h
  have he := congrArg (fun f : BoundedSequences => f 0) h
  classical
  simp [qj, Mark.zero] at he

theorem ql {L : q6 →L[ℂ] ℂ}
    (hL : ∀ (f : q6) (c : ℂ), (∀ᶠ n in atTop, f n = c) → L f = c)
    {f : BoundedSequences} {s : ℕ → ℤ} {n : ℤ} {c : ℂ}
    (h : ∀ᶠ k in atTop, f (n + s k) = c) :
    (qh L s : BoundedSequences →L[ℂ] BoundedSequences) f n = c :=
  hL (qd f s n) c h

theorem qm {L : q6 →L[ℂ] ℂ}
    (hL : ∀ (f : q6) (c : ℂ), (∀ᶠ n in atTop, f n = c) → L f = c)
    (i j : ℕ) :
    ((qh L (fun k => digit (loExp i k)) *
      qh L (fun l => digit (hiExp j l)) : A) :
      BoundedSequences →L[ℂ] BoundedSequences) qi =
      if i = j then qi else 0 := by
  classical
  ext n
  let c : ℂ := (if i = j then qi else 0) n
  change (qh L (fun k => digit (loExp i k)) : BoundedSequences →L[ℂ] BoundedSequences)
    ((qh L (fun l => digit (hiExp j l)) : BoundedSequences →L[ℂ] BoundedSequences) qi)
    n = c
  apply ql hL
  refine eventually_atTop.mpr ⟨n.natAbs, fun k hk => ?_⟩
  have hsmall : small (loExp i k) n := by
    have h := Nat.right_le_pair i k
    unfold small loExp
    omega
  apply ql hL
  refine eventually_atTop.mpr ⟨loExp i k, fun l hl => ?_⟩
  have hab : loExp i k < hiExp j l := by
    have h := Nat.right_le_pair j l
    unfold hiExp
    omega
  have he : n + digit (loExp i k) + digit (hiExp j l) =
      code (loExp i k) (hiExp j l) n := by unfold code; ring
  rw [he, qj, q5 hab hsmall]
  by_cases hij : i = j <;> simp [c, hij, qj]

section Quotient

variable {R : Type} [NormedRing R]

theorem qn [CompleteSpace R] {M : Ideal R} (hM : M.IsMaximal) :
    IsClosed (M : Set R) := by
  let J : Ideal R := M.topologicalClosure
  have hJ : J ≠ ⊤ := by
    intro ht
    have hc : (1 : R) ∈ closure (M : Set R) := by
      change (1 : R) ∈ J
      rw [ht]
      trivial
    obtain ⟨x, hx, hxM⟩ := mem_closure_iff_nhds.mp hc _ (Units.isOpen.mem_nhds isUnit_one)
    exact hM.ne_top (M.eq_top_of_isUnit_mem hxM hx)
  have he : J = M := (hM.out.le_iff_eq hJ).mp M.le_topologicalClosure
  rw [← he]
  exact M.isClosed_topologicalClosure

variable [NormedAlgebra ℂ R]

def qo (M : Ideal R) : Submodule ℂ R := M.restrictScalars ℂ

abbrev qMap (M : Ideal R) := (qo M).mkQ

theorem qp (M : Ideal R) (r : R) : qMap M r = 0 ↔ r ∈ M :=
  Submodule.Quotient.mk_eq_zero (qo M)

def qq (M : Ideal R) (a : R) :
    (R ⧸ qo M) →L[ℂ] (R ⧸ qo M) :=
  (qo M).liftQL
    ((qo M).mkQL.comp (ContinuousLinearMap.mul ℂ R a))
    (fun r hr => (qp M (a * r)).mpr (M.mul_mem_left a hr))

@[simp] theorem qr (M : Ideal R) (a r : R) :
    qq M a (qMap M r) = qMap M (a * r) := rfl

theorem qs (M : Ideal R) (a : R) : ‖qq M a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  by_cases ha : a = 0
  · subst a
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    rw [qr, zero_mul, map_zero, norm_zero, norm_zero, zero_mul]
  · have hn := norm_pos_iff.mpr ha
    calc
      ‖qq M a x‖ = ‖a‖ * (‖qq M a x‖ / ‖a‖) := by field_simp
      _ ≤ ‖a‖ * ‖x‖ := by
        refine mul_le_mul_of_nonneg_left (QuotientAddGroup.le_norm_iff.mpr ?_) hn.le
        intro r hr
        change qMap M r = x at hr
        rw [← hr, qr]
        apply (div_le_iff₀ hn).mpr
        rw [mul_comm]
        exact (QuotientAddGroup.norm_mk_le_norm).trans (norm_mul_le a r)

def qt (M : Ideal R) : R →ₐ[ℂ] ((R ⧸ qo M) →L[ℂ] (R ⧸ qo M)) where
  toFun := qq M
  map_zero' := by
    ext x
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change qq M 0 (qMap M r) = 0
    rw [qr, zero_mul, map_zero]
  map_one' := by
    ext x
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change qq M 1 (qMap M r) = qMap M r
    rw [qr, one_mul]
  map_add' a b := by
    ext x
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change qq M (a + b) (qMap M r) =
      qq M a (qMap M r) + qq M b (qMap M r)
    rw [qr, qr, qr, add_mul, map_add]
  map_mul' a b := by
    ext x
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change qq M (a * b) (qMap M r) = qq M a (qq M b (qMap M r))
    rw [qr, qr, qr, mul_assoc]
  commutes' c := by
    ext x
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change qq M (algebraMap ℂ R c) (qMap M r) = c • qMap M r
    rw [qr, ← Algebra.smul_def, map_smul]

theorem qu (M : Ideal R) [IsClosed (qo M : Set R)] :
    Continuous (qt M) := by
  let f := (qt M).toLinearMap
  have hf (a : R) : ‖f a‖ ≤ 1 * ‖a‖ := by
    rw [one_mul]
    exact qs M a
  exact AddMonoidHomClass.continuous_of_bound f 1 hf

theorem qv {M : Ideal R} (hM : M.IsMaximal)
    (V : Submodule ℂ (R ⧸ qo M))
    (hV : ∀ (a : R) (x : R ⧸ qo M), x ∈ V → qt M a x ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let N : Ideal R := {
    carrier := {r | qMap M r ∈ V}
    zero_mem' := by
      change qMap M 0 ∈ V
      rw [map_zero]
      exact V.zero_mem
    add_mem' := by
      intro r s hr hs
      change qMap M (r + s) ∈ V
      rw [map_add]
      exact V.add_mem hr hs
    smul_mem' := by
      intro a r hr
      change qMap M (a * r) ∈ V
      rw [← qr]
      exact hV a _ hr }
  have hMN : M ≤ N := by
    intro r hr
    change qMap M r ∈ V
    rw [(qp M r).mpr hr]
    exact V.zero_mem
  by_cases hN : N = ⊤
  · right
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change r ∈ N
    rw [hN]
    trivial
  · left
    have hNM := (hM.out.le_iff_eq hN).mp hMN
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨r, rfl⟩ := (qo M).mkQ_surjective x
    change r ∈ N at hx
    rw [hNM] at hx
    rw [Submodule.mem_bot]
    exact (qp M r).mpr hx

end Quotient

def qw : Ideal A where
  carrier := {a | (a : BoundedSequences →L[ℂ] BoundedSequences) qi = 0}
  zero_mem' := by
    change (0 : BoundedSequences →L[ℂ] BoundedSequences) qi = 0
    rfl
  add_mem' := by
    intro a b ha hb
    change (a : BoundedSequences →L[ℂ] BoundedSequences) qi = 0 at ha
    change (b : BoundedSequences →L[ℂ] BoundedSequences) qi = 0 at hb
    change (a : BoundedSequences →L[ℂ] BoundedSequences) qi +
      (b : BoundedSequences →L[ℂ] BoundedSequences) qi = 0
    rw [ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    change (b : BoundedSequences →L[ℂ] BoundedSequences) qi = 0 at hb
    change (a : BoundedSequences →L[ℂ] BoundedSequences)
      ((b : BoundedSequences →L[ℂ] BoundedSequences) qi) = 0
    rw [hb, map_zero]

theorem qx : qw ≠ ⊤ := by
  intro h
  have hm := (Ideal.eq_top_iff_one _).mp h
  exact qk (show qi = 0 from hm)

theorem qy {X : Type} [AddCommGroup X] [Module ℂ X]
    (v : ℕ → X) (p : ℕ → X →ₗ[ℂ] X) (u : X) (hu : u ≠ 0)
    (h : ∀ i j, p i (v j) = if i = j then u else 0) :
    LinearIndependent ℂ v := by
  refine linearIndependent_iff.mpr (fun l hl => Finsupp.ext (fun i => ?_))
  change l i = 0
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  have he := congrArg (p i) hl
  simp only [map_zero, map_sum, map_smul, h] at he
  have he' : l i • u = 0 := by
    rw [Finset.sum_eq_single i] at he
    · simpa using he
    · intro j hj hji
      simp [Ne.symm hji]
    · intro hi
      simp [Finsupp.notMem_support_iff.mp hi]
  exact (smul_eq_zero.mp he').resolve_right hu

theorem qz {R : Type} [NormedRing R] [NormedAlgebra ℂ R]
    {M : Ideal R} (hM : M.IsMaximal) (a b : ℕ → R)
    (hrel : ∀ i j, a i * b j - (if i = j then 1 else 0) ∈ M) :
    ¬ FiniteDimensional ℂ (R ⧸ qo M) := by
  intro hfinite
  have hu : qMap M 1 ≠ 0 := by
    intro hz
    exact hM.ne_top ((Ideal.eq_top_iff_one _).mpr ((qp M 1).mp hz))
  have h (i j : ℕ) :
      qq M (a i) (qMap M (b j)) = if i = j then qMap M 1 else 0 := by
    rw [qr]
    have he := (qp M _).mpr (hrel i j)
    rw [map_sub, sub_eq_zero] at he
    by_cases hij : i = j <;> simpa only [hij, if_true, if_false, map_zero] using he
  have hind := qy (fun j => qMap M (b j))
    (fun i => (qq M (a i)).toLinearMap) (qMap M 1) hu h
  exact Module.Finite.not_linearIndependent_of_infinite _ hind

theorem qA {L : q6 →L[ℂ] ℂ}
    (hL : ∀ (f : q6) (c : ℂ), (∀ᶠ n in atTop, f n = c) → L f = c)
    (i j : ℕ) :
    qh L (fun k => digit (loExp i k)) * qh L (fun l => digit (hiExp j l)) -
      (if i = j then 1 else 0) ∈ qw := by
  have h := qm hL i j
  let d : A := qh L (fun k => digit (loExp i k)) *
    qh L (fun l => digit (hiExp j l))
  change (d - (if i = j then 1 else 0)) ∈ qw
  split_ifs with hij
  · change (d : BoundedSequences →L[ℂ] BoundedSequences) qi - qi = 0
    change (d : BoundedSequences →L[ℂ] BoundedSequences) qi = _ at h
    rw [h, if_pos hij, sub_self]
  · change (d : BoundedSequences →L[ℂ] BoundedSequences) qi - 0 = 0
    change (d : BoundedSequences →L[ℂ] BoundedSequences) qi = _ at h
    rw [h, if_neg hij, sub_zero]

theorem qB {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (closedOnly : Bool) {M : Ideal R} (hM : M.IsMaximal) (a b : ℕ → R)
    (hrel : ∀ i j, a i * b j - (if i = j then 1 else 0) ∈ M) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
      ¬ FiniteDimensional ℂ X ∧
        ∃ π : R →ₐ[ℂ] (X →L[ℂ] X), Continuous π ∧
          ∀ V : Submodule ℂ X, (closedOnly = true → IsClosed (V : Set X)) →
            (∀ (b : R) (x : X), x ∈ V → π b x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  have hc : IsClosed (qo M : Set R) := qn hM
  exact ⟨R ⧸ qo M, inferInstance, inferInstance, inferInstance,
    qz hM a b hrel, qt M, qu M,
    fun V _ hV => qv hM V hV⟩

theorem qC (closedOnly : Bool) : hasIrreducibleRepresentation closedOnly := by
  obtain ⟨L, hL⟩ := qc
  obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal qw qx
  have hcomm : IsClosed (shiftCommutant : Set (BoundedSequences →L[ℂ] BoundedSequences)) :=
    Set.isClosed_centralizer _
  have hcomplete : CompleteSpace A := hcomm.completeSpace_coe
  exact qB (R := A) closedOnly hM
    (fun i => qh L (fun k => digit (loExp i k)))
    (fun j => qh L (fun l => digit (hiExp j l)))
    (fun i j => hKM (qA hL i j))

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_275144.main := by
  exact ⟨OMA_Helpers.qC false, OMA_Helpers.qC true⟩
