import OMAStatements.S_mo_432547

/- Independent 2x2 operator-ball plus square-zero-shifts counterexample.
   Supplied formal statement: @Aryan-Poonacha, PR #115558.
   General matrix, norm and limit ingredients: Mathlib contributors. -/

open Filter Matrix
open scoped Topology
namespace D8StableLie
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

def Bound (A : Mat) : Prop := ∀ v : Vec, ‖A.mulVec v‖ ≤ (1/2:ℝ)*‖v‖

theorem bound_comm {A B : Mat} (ha : Bound A) (hb : Bound B) : Bound (A*B-B*A) := by
  intro v
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc
    ‖A.mulVec (B.mulVec v) - B.mulVec (A.mulVec v)‖ ≤
        ‖A.mulVec (B.mulVec v)‖ + ‖B.mulVec (A.mulVec v)‖ := norm_sub_le _ _
    _ ≤ (1/2:ℝ)*‖B.mulVec v‖ + (1/2:ℝ)*‖A.mulVec v‖ := add_le_add (ha _) (hb _)
    _ ≤ (1/2:ℝ)*((1/2:ℝ)*‖v‖) + (1/2:ℝ)*((1/2:ℝ)*‖v‖) := by nlinarith [hb v, ha v]
    _ = (1/2:ℝ)*‖v‖ := by ring

theorem bound_stable {A : Mat} (ha : Bound A) (v : Vec) :
    Tendsto (fun n : ℕ => (A^n).mulVec v) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, ‖(A^n).mulVec v‖ ≤ (1/2:ℝ)^n * ‖v‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc
        ‖A.mulVec ((A^n).mulVec v)‖ ≤ (1/2:ℝ)*‖(A^n).mulVec v‖ := ha _
        _ ≤ (1/2:ℝ)*((1/2:ℝ)^n*‖v‖) := by gcongr
        _ = (1/2:ℝ)^(n+1)*‖v‖ := by ring
  apply squeeze_zero_norm hb
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_const ‖v‖

noncomputable def N (i : Fin 3) : Mat :=
  if i=0 then !![0,1/4;0,0]
  else if i=1 then !![0,0;1/4,0]
  else !![1/4,1/4;-(1/4),-(1/4)]

theorem bound_of_entries {A : Mat} (h : ∀ i j, |A i j| ≤ (1/4:ℝ)) : Bound A := by
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs]
  change |A i 0 * v 0 + A i 1 * v 1| ≤ (1/2:ℝ)*‖v‖
  calc
    |A i 0 * v 0 + A i 1 * v 1| ≤ |A i 0 * v 0| + |A i 1 * v 1| := abs_add_le _ _
    _ = |A i 0| * ‖v 0‖ + |A i 1| * ‖v 1‖ := by simp [abs_mul, Real.norm_eq_abs]
    _ ≤ (1/4:ℝ)*‖v‖ + (1/4:ℝ)*‖v‖ := by
      gcongr
      · exact h i 0
      · exact norm_le_pi_norm v 0
      · exact h i 1
      · exact norm_le_pi_norm v 1
    _ = (1/2:ℝ)*‖v‖ := by ring

theorem N_bound (i : Fin 3) : Bound (N i) := by
  apply bound_of_entries
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [N]

theorem N_square (i : Fin 3) : N i * N i = 0 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [N, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def c : ℝ := 15/16
noncomputable def A (i : Fin 3) : Mat := c • (1 : Mat) + N i

theorem squarezero_power {M : Mat} (hm : M*M=0) (n : ℕ) :
    (c • (1 : Mat) + M)^(n+1) = c^(n+1) • (1 : Mat) + (((n+1:ℕ):ℝ)*c^n) • M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih]
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      hm, smul_zero, add_zero, smul_smul]
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    module

theorem special_stable (i : Fin 3) (v : Vec) :
    Tendsto (fun n : ℕ => (A i ^ n).mulVec v) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hp : Tendsto (fun n : ℕ => c^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [c]) (by norm_num [c])
  have hn : Tendsto (fun n : ℕ => (n:ℝ)*c^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num [c]) (by norm_num [c])
  have hnc : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*c^n) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, zero_add] using hn.add hp
  have hps : Tendsto (fun n : ℕ => c^(n+1)) atTop (𝓝 0) :=
    hp.comp (tendsto_add_atTop_nat 1)
  have hl := (hps.smul tendsto_const_nhds (g := fun _ : ℕ => v)).add
    (hnc.smul tendsto_const_nhds (g := fun _ : ℕ => (N i).mulVec v))
  simpa only [A, squarezero_power (N_square i), Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, zero_smul, add_zero] using hl


theorem numeric_obstruction (s t h : ℝ)
    (hs : |s| < (1/4:ℝ)) (ht : |t| < (1/4:ℝ))
    (hh : |h+s-t| < (1/4:ℝ)) (he : h^2+4*s*t=1) : False := by
  rcases abs_lt.mp hs with ⟨hs0,hs1⟩
  rcases abs_lt.mp ht with ⟨ht0,ht1⟩
  rcases abs_lt.mp hh with ⟨hh0,hh1⟩
  have h0 : -(3/4:ℝ) < h := by linarith
  have h1 : h < (3/4:ℝ) := by linarith
  have hs2 : s^2 < (1/16:ℝ) := by
    nlinarith [mul_pos (show 0 < (1/4:ℝ)-s by linarith) (show 0 < (1/4:ℝ)+s by linarith)]
  have ht2 : t^2 < (1/16:ℝ) := by
    nlinarith [mul_pos (show 0 < (1/4:ℝ)-t by linarith) (show 0 < (1/4:ℝ)+t by linarith)]
  have hh2 : h^2 < (9/16:ℝ) := by
    nlinarith [mul_pos (show 0 < (3/4:ℝ)-h by linarith) (show 0 < (3/4:ℝ)+h by linarith)]
  nlinarith [sq_nonneg (s-t)]

theorem no_basis (U : Matˣ)
    (hu : ∀ i : Fin 3, ∀ j : Fin 2,
      |((U:Mat)*A i*(↑(U⁻¹):Mat)) j j| < 1) : False := by
  let R : Mat := U
  let Q : Mat := ↑(U⁻¹)
  let Z (i : Fin 3) : Mat := R*N i*Q
  have htrace (i : Fin 3) : Z i 0 0 + Z i 1 1 = 0 := by
    have ht := Matrix.trace_units_conj U (N i)
    have hN : Matrix.trace (N i) = 0 := by
      fin_cases i <;> norm_num [N, Matrix.trace, Fin.sum_univ_two]
    rw [hN] at ht
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using ht
  have hRQ : R*Q = 1 := Units.mul_inv U
  have hcj (i : Fin 3) : R*A i*Q = c • (1:Mat) + Z i := by
    dsimp [A,Z]
    simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one]
    congr 1
    rw [hRQ]
  have hb (i : Fin 3) : |Z i 0 0| < (1/16:ℝ) := by
    have hu0 := (abs_lt.mp (hu i 0)).2
    have hu1 := (abs_lt.mp (hu i 1)).2
    change (R*A i*Q) 0 0 < 1 at hu0
    change (R*A i*Q) 1 1 < 1 at hu1
    rw [hcj i] at hu0 hu1
    norm_num [c,Matrix.add_apply,Matrix.smul_apply] at hu0 hu1
    rw [abs_lt]
    constructor <;> nlinarith [htrace i]
  let s := R 0 0 * Q 1 0
  let t := R 0 1 * Q 0 0
  let h := R 0 0 * Q 0 0 - R 0 1 * Q 1 0
  have hz0 : Z 0 0 0 = s/4 := by
    dsimp [Z,N,s]
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hz1 : Z 1 0 0 = t/4 := by
    dsimp [Z,N,t]
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hz2 : Z 2 0 0 = (h+s-t)/4 := by
    dsimp [Z,N,h,s,t]
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hR : R*Q = 1 := Units.mul_inv U
  have h00 : R 0 0*Q 0 0+R 0 1*Q 1 0=1 := by
    have hh := congrArg (fun M : Mat => M 0 0) hR
    simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,ite_true] using hh
  have hid : h^2+4*s*t=1 := by
    dsimp [h,s,t]
    calc
      _ = (R 0 0*Q 0 0+R 0 1*Q 1 0)^2 := by ring
      _ = 1 := by rw [h00]; norm_num
  have hs : |s| < (1/4:ℝ) := by
    have hb0 := hb 0
    rw [hz0,abs_div] at hb0
    norm_num at hb0
    linarith
  have ht : |t| < (1/4:ℝ) := by
    have hb1 := hb 1
    rw [hz1,abs_div] at hb1
    norm_num at hb1
    linarith
  have hh : |h+s-t| < (1/4:ℝ) := by
    have hb2 := hb 2
    rw [hz2,abs_div] at hb2
    norm_num at hb2
    linarith
  exact numeric_obstruction s t h hs ht hh hid


def S : Set Mat := {B | Bound B ∨ ∃ i : Fin 3, B = A i}

theorem shift_comm (a b : ℝ) (M N : Mat) :
    (a • (1:Mat)+M)*(b • (1:Mat)+N) -
      (b • (1:Mat)+N)*(a • (1:Mat)+M) = M*N-N*M := by
  simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,smul_smul]
  module

theorem S_decomp {B : Mat} (hb : B ∈ S) :
    ∃ a : ℝ, ∃ M : Mat, B = a • (1:Mat)+M ∧ Bound M := by
  rcases hb with hb | ⟨i,rfl⟩
  · exact ⟨0,B,by simp,hb⟩
  · exact ⟨c,N i,rfl,N_bound i⟩

theorem S_comm {B C : Mat} (hb : B ∈ S) (hc : C ∈ S) : B*C-C*B ∈ S := by
  rcases S_decomp hb with ⟨a,M,rfl,hM⟩
  rcases S_decomp hc with ⟨b,N,rfl,hN⟩
  apply Or.inl
  rw [shift_comm]
  exact bound_comm hM hN

theorem S_stable {B : Mat} (hb : B ∈ S) (v : Vec) :
    Tendsto (fun n : ℕ => (B^n).mulVec v) atTop (𝓝 0) := by
  rcases hb with hb | ⟨i,rfl⟩
  · exact bound_stable hb v
  · exact special_stable i v

theorem full_target : ¬ (∀ (n : ℕ), ∀ S : Set (Matrix (Fin n) (Fin n) ℝ),
      (∀ A ∈ S, ∀ v : Fin n → ℝ,
        Tendsto (fun k : ℕ => (A ^ k).mulVec v) atTop (nhds 0)) →
      (∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S) →
      ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, ∀ A ∈ S, ∀ i j : Fin n, j ≤ i →
        abs (((↑P : Matrix (Fin n) (Fin n) ℝ) * A *
          (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) i j) < 1) := by
  intro h
  obtain ⟨U,hU⟩ := h 2 S (fun B hB v => S_stable hB v)
    (fun B hB C hC => S_comm hB hC)
  apply no_basis U
  intro i j
  exact hU (A i) (Or.inr ⟨i,rfl⟩) j j le_rfl

end D8StableLie

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432547.main) :=
  D8StableLie.full_target
