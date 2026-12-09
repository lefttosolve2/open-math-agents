import OMAStatements.S_mo_180947
import Mathlib

-- Problem: Accessible subgroups of free groups
-- Statement: statements/mo-180947.lean (declaration OMA.S_mo_180947.main)
-- Credit: @mjkang-estrella

-- Proof outline. `FreeGroup (Fin r)` is mapped to `SL(2, ℤ)` by `FreeGroup.lift (gen r)`, where
-- `gen r 0` is the translation by `2r` and `gen r j` (for `j ≥ 1`) is the parabolic
-- `[[1 + 4j, -8j²], [2, 1 - 4j]]` fixing the real point `2j`. Mathlib's ping-pong lemma on the upper
-- half-plane shows this map is injective. The chain is `Gc r n = {w | 2^(n+1) ∣ c(w)}` where `c(w)`
-- is the lower-left entry of the image of `w`; the intersection is `{w | c(w) = 0}`, which contains
-- the first generator and embeds into `ℤ` through the upper-right entry, so it is cyclic.

open Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace MO180947

/-- Parabolic generator fixing the real point `p`: `T^p * [[1,0],[2,1]] * T^(-p)`. -/
def P (p : ℤ) : SL(2, ℤ) :=
  ⟨!![1 + 2 * p, -2 * p ^ 2; 2, 1 - 2 * p], by simp [det_fin_two_of]; ring⟩

def Tm (t : ℤ) : SL(2, ℤ) := ⟨!![1, t; 0, 1], by simp [det_fin_two_of]⟩

lemma ent_mul (A B : SL(2, ℤ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.1 * B.1) i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j
  rw [Matrix.mul_apply, Fin.sum_univ_two]

lemma T_zpow_eq (t : ℤ) : T ^ t = Tm t := Subtype.ext (coe_T_zpow t)

lemma conj_P (p : ℤ) : S * T ^ (-p) * P p = T ^ (-2 : ℤ) * (S * T ^ (-p)) := by
  rw [T_zpow_eq, T_zpow_eq]
  ext i j
  repeat rw [ent_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Tm, P, S] <;> ring

lemma re_ST (p : ℤ) (z : ℍ) :
    ((S * T ^ (-p)) • z).re = -(z.re - p) / ((z.re - p) ^ 2 + z.im ^ 2) := by
  rw [mul_smul, modular_T_zpow_smul, modular_S_smul]
  simp only [mk_re, coe_vadd, Complex.inv_re, Complex.normSq_apply, Complex.neg_re,
    Complex.neg_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  have h1 : (z : ℂ).re = z.re := rfl
  have h2 : (z : ℂ).im = z.im := rfl
  rw [h1, h2]
  push_cast
  ring


/-- The generators: a translation by `2r` and parabolics fixing `2j`. -/
def gen (r : ℕ) (j : Fin r) : SL(2, ℤ) :=
  if (j : ℕ) = 0 then Tm (2 * (r : ℤ)) else P (2 * ((j : ℕ) : ℤ))

/-- The ping-pong coordinate of the `j`-th generator; `gen r j` shifts it by `2`. -/
noncomputable def psi (r : ℕ) (j : Fin r) (z : ℍ) : ℝ :=
  if (j : ℕ) = 0 then z.re / r - 1 else -((S * T ^ (-(2 * ((j : ℕ) : ℤ)))) • z).re

lemma psi_gen {r : ℕ} (hr : 0 < r) (j : Fin r) (z : ℍ) :
    psi r j (gen r j • z) = psi r j z + 2 := by
  unfold psi gen
  split_ifs with h
  · rw [← T_zpow_eq, modular_T_zpow_smul, vadd_re]
    have : (r : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · rw [← mul_smul, conj_P, mul_smul, modular_T_zpow_smul, vadd_re]
    push_cast
    ring

lemma psi_gen_inv {r : ℕ} (hr : 0 < r) (j : Fin r) (z : ℍ) :
    psi r j ((gen r j)⁻¹ • z) = psi r j z - 2 := by
  have := psi_gen hr j ((gen r j)⁻¹ • z)
  rw [smul_inv_smul] at this
  linarith

def X (r : ℕ) (j : Fin r) : Set ℍ := {z | 1 ≤ psi r j z}
def Y (r : ℕ) (j : Fin r) : Set ℍ := {z | psi r j z ≤ -1}

lemma psi_ne {r : ℕ} (j : Fin r) (h : (j : ℕ) ≠ 0) (z : ℍ) :
    psi r j z = (z.re - 2 * (j : ℕ)) / ((z.re - 2 * (j : ℕ)) ^ 2 + z.im ^ 2) := by
  unfold psi
  rw [if_neg h, re_ST]
  push_cast
  ring

lemma floor_X {r : ℕ} (hr : 0 < r) (j : Fin r) (z : ℍ) (hz : z ∈ X r j) :
    ((j : ℕ) = 0 → 2 * (r : ℤ) ≤ ⌊z.re⌋) ∧ ((j : ℕ) ≠ 0 → ⌊z.re⌋ = 2 * ((j : ℕ) : ℤ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hz' : 1 ≤ z.re / r - 1 := by
      have := hz; simp only [X, psi, if_pos h, Set.mem_ofPred_eq] at this; exact this
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have : 2 * (r : ℝ) ≤ z.re := by
      have := (le_div_iff₀ hr').mp (by linarith : (2 : ℝ) ≤ z.re / r)
      linarith
    exact Int.le_floor.mpr (by push_cast; linarith)
  · have hz' := hz
    simp only [X, Set.mem_ofPred_eq, psi_ne j h] at hz'
    have hy := z.im_pos
    set u := z.re - 2 * ((j : ℕ) : ℝ) with hu
    have hD : 0 < u ^ 2 + z.im ^ 2 := by positivity
    have h1 : u ^ 2 + z.im ^ 2 ≤ u := by
      have := (le_div_iff₀ hD).mp hz'; linarith
    have hu0 : 0 < u := by nlinarith
    have hu1 : u < 1 := by nlinarith
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

lemma floor_Y {r : ℕ} (hr : 0 < r) (j : Fin r) (z : ℍ) (hz : z ∈ Y r j) :
    ((j : ℕ) = 0 → ⌊z.re⌋ ≤ 0) ∧ ((j : ℕ) ≠ 0 → ⌊z.re⌋ = 2 * ((j : ℕ) : ℤ) - 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hz' : z.re / r - 1 ≤ -1 := by
      have := hz; simp only [Y, psi, if_pos h, Set.mem_ofPred_eq] at this; exact this
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have : z.re ≤ 0 := by
      have h2 : z.re / r ≤ 0 := by linarith
      by_contra hc
      push Not at hc
      have := div_pos hc hr'
      linarith
    have : ⌊z.re⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · have hz' := hz
    simp only [Y, Set.mem_ofPred_eq, psi_ne j h] at hz'
    have hy := z.im_pos
    set u := z.re - 2 * ((j : ℕ) : ℝ) with hu
    have hD : 0 < u ^ 2 + z.im ^ 2 := by positivity
    have h1 : u ≤ -(u ^ 2 + z.im ^ 2) := by
      have := (div_le_iff₀ hD).mp hz'; linarith
    have hu0 : u < 0 := by nlinarith
    have hu1 : -1 < u := by nlinarith
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

lemma X_nonempty {r : ℕ} (hr : 0 < r) (j : Fin r) : (X r j).Nonempty := by
  by_cases h : (j : ℕ) = 0
  · refine ⟨((2 * r : ℕ) : ℝ) +ᵥ UpperHalfPlane.I, ?_⟩
    simp only [X, psi, if_pos h, Set.mem_ofPred_eq, vadd_re, I_re]
    have hr' : (r : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    linarith
  · refine ⟨(S * T ^ (-(2 * ((j : ℕ) : ℤ))))⁻¹ • ((-1 : ℝ) +ᵥ UpperHalfPlane.I), ?_⟩
    simp only [X, psi, if_neg h, Set.mem_ofPred_eq, smul_inv_smul, vadd_re, I_re]
    norm_num

theorem gen_injective {r : ℕ} (hr : 2 ≤ r) : Function.Injective (FreeGroup.lift (gen r)) := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have hr0 : 0 < r := by omega
  refine FreeGroup.injective_lift_of_ping_pong (gen r) (X r) (Y r) (X_nonempty hr0)
    ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have a := floor_X hr0 i z hi
    have b := floor_X hr0 j z hj
    have := i.isLt; have := j.isLt
    by_cases h1 : (i : ℕ) = 0 <;> by_cases h2 : (j : ℕ) = 0
    · omega
    · have := a.1 h1; have := b.2 h2; omega
    · have := a.2 h1; have := b.1 h2; omega
    · have := a.2 h1; have := b.2 h2; omega
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have a := floor_Y hr0 i z hi
    have b := floor_Y hr0 j z hj
    have := i.isLt; have := j.isLt
    by_cases h1 : (i : ℕ) = 0 <;> by_cases h2 : (j : ℕ) = 0
    · omega
    · have := a.1 h1; have := b.2 h2; omega
    · have := a.2 h1; have := b.1 h2; omega
    · have := a.2 h1; have := b.2 h2; omega
  · intro i j
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    have a := floor_X hr0 i z hi
    have b := floor_Y hr0 j z hj
    have := i.isLt; have := j.isLt
    by_cases h1 : (i : ℕ) = 0 <;> by_cases h2 : (j : ℕ) = 0
    · have := a.1 h1; have := b.1 h2; omega
    · have := a.1 h1; have := b.2 h2; omega
    · have := a.2 h1; have := b.1 h2; omega
    · have := a.2 h1; have := b.2 h2; omega
  · intro i z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    simp only [Y, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw
    show 1 ≤ psi r i (gen r i • w)
    rw [psi_gen hr0]
    linarith
  · intro i z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    simp only [X, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw
    show psi r i ((gen r i)⁻¹ • w) ≤ -1
    rw [psi_gen_inv hr0]
    linarith


/-! ## Entries of products and inverses in `SL(2, ℤ)` -/

lemma det2 (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

lemma inv00 (A : SL(2, ℤ)) : A⁻¹ 0 0 = A 1 1 := by
  change (adjugate A.1) 0 0 = A.1 1 1
  simp [adjugate_fin_two]

lemma inv10 (A : SL(2, ℤ)) : A⁻¹ 1 0 = -A 1 0 := by
  change (adjugate A.1) 1 0 = -A.1 1 0
  simp [adjugate_fin_two]

lemma inv01 (A : SL(2, ℤ)) : A⁻¹ 0 1 = -A 0 1 := by
  change (adjugate A.1) 0 1 = -A.1 0 1
  simp [adjugate_fin_two]

lemma inv11 (A : SL(2, ℤ)) : A⁻¹ 1 1 = A 0 0 := by
  change (adjugate A.1) 1 1 = A.1 0 0
  simp [adjugate_fin_two]

lemma one00 : (1 : SL(2, ℤ)) 0 0 = 1 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1; simp
lemma one01 : (1 : SL(2, ℤ)) 0 1 = 0 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0; simp
lemma one10 : (1 : SL(2, ℤ)) 1 0 = 0 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0; simp
lemma one11 : (1 : SL(2, ℤ)) 1 1 = 1 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1; simp

/-- Matrices `[[a, b], [c, d]]` with `a ≡ d ≡ 1 (mod 4)` and `b, c` even. -/
def Sg : Subgroup SL(2, ℤ) where
  carrier := {A | 4 ∣ A 0 0 - 1 ∧ 4 ∣ A 1 1 - 1 ∧ 2 ∣ A 0 1 ∧ 2 ∣ A 1 0}
  mul_mem' := by
    intro A B ⟨ha, hd, hb, hc⟩ ⟨he, hh, hf, hg⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 4 ∣ (A * B) 0 0 - 1
      rw [ent_mul]
      have e : A 0 0 * B 0 0 + A 0 1 * B 1 0 - 1
          = (A 0 0 - 1) * B 0 0 + (B 0 0 - 1) + A 0 1 * B 1 0 := by ring
      have h4 : (4 : ℤ) ∣ A 0 1 * B 1 0 := by
        have := mul_dvd_mul hb hg; norm_num at this; exact this
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) he) h4
    · show 4 ∣ (A * B) 1 1 - 1
      rw [ent_mul]
      have e : A 1 0 * B 0 1 + A 1 1 * B 1 1 - 1
          = A 1 0 * B 0 1 + ((A 1 1 - 1) * B 1 1 + (B 1 1 - 1)) := by ring
      have h4 : (4 : ℤ) ∣ A 1 0 * B 0 1 := by
        have := mul_dvd_mul hc hf; norm_num at this; exact this
      rw [e]
      exact dvd_add h4 (dvd_add (dvd_mul_of_dvd_left hd _) hh)
    · show 2 ∣ (A * B) 0 1
      rw [ent_mul]
      exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_left hb _)
    · show 2 ∣ (A * B) 1 0
      rw [ent_mul]
      exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right hg _)
  one_mem' := by
    show 4 ∣ (1 : SL(2, ℤ)) 0 0 - 1 ∧ 4 ∣ (1 : SL(2, ℤ)) 1 1 - 1 ∧ 2 ∣ (1 : SL(2, ℤ)) 0 1 ∧
      2 ∣ (1 : SL(2, ℤ)) 1 0
    rw [one00, one11, one01, one10]
    norm_num
  inv_mem' := by
    intro A ⟨ha, hd, hb, hc⟩
    show 4 ∣ A⁻¹ 0 0 - 1 ∧ 4 ∣ A⁻¹ 1 1 - 1 ∧ 2 ∣ A⁻¹ 0 1 ∧ 2 ∣ A⁻¹ 1 0
    rw [inv00, inv11, inv01, inv10]
    exact ⟨hd, ha, (dvd_neg).mpr hb, (dvd_neg).mpr hc⟩

lemma gen_mem {r : ℕ} (j : Fin r) : gen r j ∈ Sg := by
  unfold gen
  split_ifs with h
  · show 4 ∣ Tm _ 0 0 - 1 ∧ 4 ∣ Tm _ 1 1 - 1 ∧ 2 ∣ Tm _ 0 1 ∧ 2 ∣ Tm _ 1 0
    simp [Tm]
  · show 4 ∣ P _ 0 0 - 1 ∧ 4 ∣ P _ 1 1 - 1 ∧ 2 ∣ P _ 0 1 ∧ 2 ∣ P _ 1 0
    simp only [P]
    refine ⟨⟨((j : ℕ) : ℤ), ?_⟩, ⟨-((j : ℕ) : ℤ), ?_⟩, ⟨-(2 * ((j : ℕ) : ℤ)) ^ 2, ?_⟩, ⟨1, ?_⟩⟩ <;>
      simp <;> ring

lemma rho_mem {r : ℕ} (w : FreeGroup (Fin r)) : FreeGroup.lift (gen r) w ∈ Sg := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Sg.one_mem
  | of x => rw [FreeGroup.lift_apply_of]; exact gen_mem x
  | inv_of x hx => rw [map_inv]; exact Sg.inv_mem hx
  | mul x y hx hy => rw [map_mul]; exact Sg.mul_mem hx hy

/-- `2^(n+1)` divides the lower-left entry. -/
def K (n : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {A | (2 : ℤ) ^ (n + 1) ∣ A 1 0}
  mul_mem' := by
    intro A B hA hB
    show _ ∣ (A * B) 1 0
    rw [ent_mul]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
  one_mem' := by
    show _ ∣ (1 : SL(2, ℤ)) 1 0
    rw [one10]
    exact dvd_zero _
  inv_mem' := by
    intro A hA
    show _ ∣ A⁻¹ 1 0
    rw [inv10]
    exact (dvd_neg).mpr hA

/-- The chain. -/
def Gc (r n : ℕ) : Subgroup (FreeGroup (Fin r)) := (K n).comap (FreeGroup.lift (gen r))

lemma mem_Gc {r n : ℕ} (w : FreeGroup (Fin r)) :
    w ∈ Gc r n ↔ (2 : ℤ) ^ (n + 1) ∣ (FreeGroup.lift (gen r) w) 1 0 := Iff.rfl

lemma Gc_zero (r : ℕ) : Gc r 0 = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  rw [mem_Gc]
  simpa using (rho_mem w).2.2.2

lemma Gc_normal (r n : ℕ) : ((Gc r (n + 1)).subgroupOf (Gc r n)).Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [mem_Gc] at hx ⊢
  rw [map_mul, map_mul, map_inv]
  have hM : (2 : ℤ) ^ (n + 1) ∣ (FreeGroup.lift (gen r) (g : FreeGroup (Fin r))) 1 0 := g.2
  obtain ⟨hx1, hw1, -, -⟩ := rho_mem (x : FreeGroup (Fin r))
  set M := FreeGroup.lift (gen r) (g : FreeGroup (Fin r))
  set X := FreeGroup.lift (gen r) (x : FreeGroup (Fin r))
  have key : (M * X * M⁻¹) 1 0
      = M 1 0 * (X 0 0 - X 1 1) * M 1 1 + M 1 1 ^ 2 * X 1 0 - M 1 0 * M 1 0 * X 0 1 := by
    rw [ent_mul, ent_mul, ent_mul, inv00, inv10]
    ring
  have h2 : (2 : ℤ) ∣ X 0 0 - X 1 1 := by omega
  have h1 : (2 : ℤ) ^ (n + 1 + 1) ∣ M 1 0 * (X 0 0 - X 1 1) := by
    rw [pow_succ]; exact mul_dvd_mul hM h2
  have h3 : (2 : ℤ) ^ (n + 1 + 1) ∣ M 1 0 * M 1 0 := by
    have := mul_dvd_mul hM hM
    rw [← pow_add] at this
    exact (pow_dvd_pow 2 (by omega)).trans this
  rw [key]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left hx _ |>.trans
    (by rw [mul_comm]))) (dvd_mul_of_dvd_left h3 _)


lemma P_pow (p : ℤ) (k : ℕ) :
    (P p ^ k) 1 0 = 2 * k ∧ (P p ^ k) 1 1 = 1 - 2 * k * p := by
  induction k with
  | zero => simp [one10, one11]
  | succ k ih =>
    rw [pow_succ, ent_mul, ent_mul, ih.1, ih.2]
    simp [P]
    constructor <;> ring

lemma gen_one {r : ℕ} (hr : 2 ≤ r) : gen r ⟨1, by omega⟩ = P 2 := by
  simp [gen]

lemma Gc_lt {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : Gc r (n + 1) < Gc r n := by
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨fun w hw => ?_, FreeGroup.of ⟨1, by omega⟩ ^ (2 ^ n), ?_, ?_⟩
  · rw [mem_Gc] at hw ⊢
    exact (pow_dvd_pow 2 (by omega)).trans hw
  · rw [mem_Gc, map_pow, FreeGroup.lift_apply_of, gen_one hr, (P_pow 2 _).1]
    push_cast
    rw [pow_succ']
  · rw [mem_Gc, map_pow, FreeGroup.lift_apply_of, gen_one hr, (P_pow 2 _).1]
    push_cast
    intro h
    have hpos : (0 : ℤ) < 2 * 2 ^ n := by positivity
    have := Int.le_of_dvd hpos h
    rw [pow_succ, pow_succ] at this
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) n]

lemma Gc_fi (r n : ℕ) : (Gc r n).FiniteIndex := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  let f := (SpecialLinearGroup.map (Int.castRingHom (ZMod (2 ^ (n + 1))))).comp
    (FreeGroup.lift (gen r))
  have := Subgroup.finiteIndex_ker f
  refine Subgroup.finiteIndex_of_le (H := f.ker) ?_
  intro w hw
  rw [MonoidHom.mem_ker] at hw
  rw [mem_Gc]
  have h1 : (f w) 1 0 = 0 := by
    rw [hw]
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (n + 1)))) 1 0 = 0
    simp
  have h2 : (f w) 1 0 = (((FreeGroup.lift (gen r) w) 1 0 : ℤ) : ZMod (2 ^ (n + 1))) := rfl
  rw [h2] at h1
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  exact_mod_cast this

lemma mem_H {r : ℕ} (w : FreeGroup (Fin r)) :
    w ∈ ⨅ n, Gc r n ↔ (FreeGroup.lift (gen r) w) 1 0 = 0 := by
  rw [Subgroup.mem_iInf]
  constructor
  · intro h
    by_contra hc
    set c := (FreeGroup.lift (gen r) w) 1 0
    have hd := (mem_Gc w).mp (h c.natAbs)
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow] at hd'
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hd'
    have hlt : c.natAbs < 2 ^ c.natAbs := Nat.lt_two_pow_self
    have hmono : 2 ^ c.natAbs ≤ 2 ^ (c.natAbs + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at hle
    omega
  · intro h n
    rw [mem_Gc, h]
    exact dvd_zero _

lemma H_ne_bot {r : ℕ} (hr : 2 ≤ r) : (⨅ n, Gc r n) ≠ ⊥ := by
  intro h
  have hmem : FreeGroup.of (⟨0, by omega⟩ : Fin r) ∈ ⨅ n, Gc r n := by
    rw [mem_H, FreeGroup.lift_apply_of]
    simp [gen, Tm]
  rw [h, Subgroup.mem_bot] at hmem
  exact FreeGroup.of_ne_one _ hmem

lemma ent_H {r : ℕ} (w : FreeGroup (Fin r)) (hw : w ∈ ⨅ n, Gc r n) :
    (FreeGroup.lift (gen r) w) 1 0 = 0 ∧ (FreeGroup.lift (gen r) w) 0 0 = 1 ∧
      (FreeGroup.lift (gen r) w) 1 1 = 1 := by
  have hc := (mem_H w).mp hw
  obtain ⟨ha, hd, -, -⟩ := rho_mem w
  have hdet := det2 (FreeGroup.lift (gen r) w)
  rw [hc, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hc, h1, h2⟩
  · rw [h1] at ha
    omega

/-- The upper-right entry, a homomorphism on the intersection. -/
def phi (r : ℕ) : ↥(⨅ n, Gc r n) →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd ((FreeGroup.lift (gen r) (w : FreeGroup (Fin r))) 0 1)
  map_one' := by
    simp only [OneMemClass.coe_one, map_one, one01, ofAdd_zero]
  map_mul' := by
    intro x y
    simp only [Subgroup.coe_mul, map_mul]
    rw [ent_mul, (ent_H _ x.2).2.1, (ent_H _ y.2).2.2, one_mul, mul_one, add_comm, ofAdd_add]

lemma phi_inj {r : ℕ} (hr : 2 ≤ r) : Function.Injective (phi r) := by
  intro x y hxy
  have hb : (FreeGroup.lift (gen r) (x : FreeGroup (Fin r))) 0 1
      = (FreeGroup.lift (gen r) (y : FreeGroup (Fin r))) 0 1 := by
    simpa [phi] using hxy
  apply Subtype.ext
  apply gen_injective hr
  have hx := ent_H _ x.2
  have hy := ent_H _ y.2
  ext i j
  fin_cases i <;> fin_cases j
  · simp [hx.2.1, hy.2.1]
  · simpa using hb
  · simp [hx.1, hy.1]
  · simp [hx.2.2, hy.2.2]

lemma H_fg {r : ℕ} (hr : 2 ≤ r) : (⨅ n, Gc r n).FG := by
  have hcyc : IsCyclic ↥(⨅ n, Gc r n) := isCyclic_of_injective (phi r) (phi_inj hr)
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine (Group.fg_iff_subgroup_fg _).mp (Group.fg_iff.mpr ⟨{g}, ?_, Set.finite_singleton g⟩)
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← Subgroup.zpowers_eq_closure]
  exact hg x

theorem main_proof : ∀ r : ℕ, 2 ≤ r →
    ∃ G : ℕ → Subgroup (FreeGroup (Fin r)),
      G 0 = ⊤ ∧
      StrictAnti G ∧
      (∀ n, ((G (n + 1)).subgroupOf (G n)).Normal) ∧
      (∀ n, (G n).FiniteIndex) ∧
      (⨅ n, G n) ≠ ⊥ ∧
      (⨅ n, G n).FG := by
  intro r hr
  exact ⟨Gc r, Gc_zero r, strictAnti_nat_of_succ_lt (Gc_lt hr), Gc_normal r, Gc_fi r,
    H_ne_bot hr, H_fg hr⟩

end MO180947

theorem OMA.solution : type_of% @OMA.S_mo_180947.main := MO180947.main_proof
