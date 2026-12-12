import OMAStatements.S_mo_330651
import Mathlib

-- Problem: mo-330651
-- Upstream: https://mathoverflow.net/questions/330651
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_330651
open OMA.S_mo_330651
variable {K : Type}

abbrev ringOf (R : CommRingData K) : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

variable [CommRing K] {d : ℕ} (x : Fin d → K)

abbrev D : CommRingData K :=
  ⟨0, 1, (· + ·), (· * ·), Neg.neg, add_assoc, zero_add, add_comm,
    add_neg_cancel, mul_assoc, one_mul, mul_comm, left_distrib⟩

lemma sm (f : Fin d → K) : rsum D f = ∑ i, f i := by
  induction d with
  | zero => simp [rsum]
  | succ n ih => rw [rsum, ih, Fin.sum_univ_castSucc]

lemma nk (n : ℕ) : natK D n = (n : K) := by
  induction n with
  | zero => simp [natK]
  | succ n ih => rw [natK, ih, Nat.cast_succ]

lemma sig (i j : Fin d) : sigma D x i j = (if i = j then 1 else 0) - x i * x j := by
  rw [sub_eq_add_neg]; rfl

lemma symmS (i j : Fin d) : sigma D x i j = sigma D x j i := by
  simp only [sig, eq_comm (a := i) (b := j), mul_comm (x i) (x j)]

lemma act (v : Fin d → K) (i : Fin d) :
    rsum D (fun j => sigma D x i j * v j) = v i - x i * dot D x v := by
  simp only [sm, sig, sub_mul, mul_assoc, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, ← Finset.mul_sum, dot]
  simp

lemma radial (i : Fin d) :
    rsum D (fun j => sigma D x i j * x j) = (1 - dot D x x) * x i := by
  rw [act]; ring

lemma col (i : Fin d) :
    rsum D (fun j => sigma D x j i * x j) = (1 - dot D x x) * x i := by
  simp_rw [symmS x _ i]
  exact radial x i

lemma tangent (i : Fin d) :
    dot D x (fun j => sigma D x j i) = (1 - dot D x x) * x i := by
  unfold dot
  change rsum D (fun j => x j * sigma D x j i) = _
  simp_rw [mul_comm (x _) (sigma _ _ _ _)]
  exact col x i

lemma square (i j : Fin d) :
    rsum D (fun k => sigma D x i k * sigma D x k j) =
      sigma D x i j + (dot D x x - 1) * (x i * x j) := by
  rw [act x (fun k => sigma D x k j), tangent]; ring

lemma tr : rsum D (fun i => sigma D x i i) = (d : K) - dot D x x := by
  simp [sm, sig, Finset.sum_sub_distrib, dot, D]

lemma density :
    rsum D (fun i => rsum D (fun j => sigma D x i j * sigma D x i j)) =
      (d : K) - 2 * dot D x x + dot D x x * dot D x x := by
  have row (i : Fin d) :
      rsum D (fun j => sigma D x i j * sigma D x i j) =
      sigma D x i i + (dot D x x - 1) * (x i * x i) := by
    conv => lhs; arg 2; ext j; rhs; rw [symmS]
    exact square x i i
  simp_rw [row]
  rw [sm, Finset.sum_add_distrib, ← Finset.mul_sum, ← sm, tr, ← sm]
  change (d : K) - dot D x x + (dot D x x - 1) * dot D x x = _
  ring

lemma scaleSum (a : K) :
    rsum D (fun i => a * x i * (a * x i)) = a^2 * dot D x x := by
  simp_rw [show ∀ i, a * x i * (a * x i) = a^2 * (x i * x i) from fun i => by ring]
  rw [sm, ← Finset.mul_sum, ← sm]; rfl

lemma diffusion (j : Fin d) :
    rsum D (fun i => 2 * x i * sigma D x i j) = 2 * (1 - dot D x x) * x j := by
  simp_rw [mul_assoc (2 : K)]
  rw [sm, ← Finset.mul_sum, ← sm]
  exact congrArg (2 * ·) (tangent x j)

lemma gen (h : K) (hh : h * 2 = 1) :
    itoGenNormSq D h x = (1 - dot D x x) * ((d : K) - dot D x x) := by
  unfold itoGenNormSq itoDrift
  rw [nk, nk]
  change rsum D (fun i => (↑(2 : ℕ) : K) * x i * -(h * ((d : K) + -1) * x i)) +
    rsum D (fun i => rsum D (fun j => sigma D x i j * sigma D x i j)) = _
  rw [density]
  push_cast
  have term (i : Fin d) : 2 * x i * -(h * ((d : K) + -1) * x i) =
      (1 - (d : K)) * (x i * x i) := by
    linear_combination (1 - (d : K)) * x i ^ 2 * hh
  simp_rw [term]
  rw [sm, ← Finset.mul_sum, ← sm]
  change (1 - (d : K)) * dot D x x + _ = _
  ring

lemma contr (i : Fin d) :
    stratContr D x i = (2 * dot D x x - (d : K) - 1) * x i := by
  have inner (j : Fin d) :
      rsum D (fun k => sigma D x k j * dsigma D x k i j) =
      -(sigma D x i j * x j + sigma D x j j * x i) := by
    change rsum D (fun k => sigma D x k j *
      -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i)) = _
    simp [sm, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib]
  unfold stratContr
  change rsum D (fun j => rsum D (fun k => sigma D x k j * dsigma D x k i j)) = _
  simp_rw [inner]
  rw [sm, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← sm, radial, ← sm, tr]
  ring

lemma drift (h : K) (hh : h * 2 = 1) (i : Fin d) :
    stratDrift D h x i = (1 - dot D x x) * x i := by
  unfold stratDrift itoDrift
  rw [nk, contr]
  change -(h * ((d : K) + -1) * x i) + -(h * ((2 * dot D x x - (d : K) - 1) * x i)) = _
  linear_combination (1 - dot D x x) * x i * hh

lemma fourth (h : K) (hh : h * 2 = 1) :
    2 * (dot D x x - 1) * itoGenNormSq D h x +
      4 * rsum D (fun j =>
        let c := rsum D (fun i => sigma D x i j * x i)
        c * c) =
    2 * ((dot D x x - 1) * (dot D x x - 1)) * (3 * dot D x x - (d : K)) := by
  simp only [gen x h hh, col, scaleSum]
  ring

lemma driftDot (h : K) (hh : h * 2 = 1) :
    dot D x (stratDrift D h x) = (1 - dot D x x) * dot D x x := by
  change rsum D (fun i => x i * stratDrift D h x i) = _
  simp_rw [drift x h hh, mul_left_comm (x _) (1 - dot D x x)]
  rw [sm, ← Finset.mul_sum, ← sm]; rfl

end OMA.Aux_mo_330651

open OMA.S_mo_330651 OMA.Aux_mo_330651

theorem OMA.solution : type_of% @OMA.S_mo_330651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R h d x hh
    let inst := ringOf R
    have cast (n : ℕ) : natK R n = (n : K) := nk n
    simp only [cast, Nat.cast_ofNat] at hh ⊢
    have he : h * 2 = 1 := hh
    refine ⟨diffusion x, density x, gen x h he, fourth x h he, ?_⟩
    intro hr
    change dot D x x = 1 at hr
    constructor
    · exact (gen x h he).trans (by rw [hr, sub_self, zero_mul]; rfl)
    · intro j
      exact (diffusion x j).trans (by rw [hr, sub_self, mul_zero, zero_mul]; rfl)
  · intro K R h d x hh
    let inst := ringOf R
    have cast (n : ℕ) : natK R n = (n : K) := nk n
    simp only [cast, Nat.cast_ofNat] at hh ⊢
    have he : h * 2 = 1 := hh
    refine ⟨contr x, drift x h he, driftDot x h he, tangent x, ?_⟩
    intro hr
    change dot D x x = 1 at hr
    constructor
    · exact (driftDot x h he).trans (by rw [hr, sub_self, zero_mul]; rfl)
    · intro j
      exact (tangent x j).trans (by rw [hr, sub_self, zero_mul]; rfl)
  · intro K R d x
    let inst := ringOf R
    have cast : natK R d = (d : K) := nk d
    dsimp only
    rw [cast]
    refine ⟨symmS x, square x, radial x, ?_, tr x⟩
    intro v hv i
    change dot D x v = 0 at hv
    exact (act x v i).trans (by rw [hv, mul_zero, sub_zero])
  · intro K R h hh hn
    let inst := ringOf R
    have cast : natK R 2 = (2 : K) := by
      have hc : natK R 2 = ((2 : ℕ) : K) := nk 2
      simpa using hc
    rw [cast] at hh
    have he : h * 2 = 1 := hh
    let e : Fin 2 → K := fun i => if i.val = 0 then 1 else 0
    let z : Fin 2 → K := fun _ => 0
    have re : dot D e e = 1 := by
      rw [dot, sm]
      change ∑ i, e i * e i = 1
      simp [e]
    have rz : dot D z z = 0 := by
      rw [dot, sm]
      change ∑ i, z i * z i = 0
      simp [z]
    have gz : itoGenNormSq D h z = 2 := by rw [gen z h he, rz]; simp
    refine ⟨re, ?_, ?_, ?_, gz.trans cast.symm, ?_⟩
    · exact (gen e h he).trans (by rw [re, sub_self, zero_mul]; rfl)
    · intro i
      exact (drift e h he i).trans (by rw [re, sub_self, zero_mul]; rfl)
    · exact (tr e).trans (by push_cast; rw [re]; change (2 : K) - 1 = 1; ring)
    · intro hz
      have ht : (2 : K) = 0 := gz.symm.trans hz
      apply hn
      change (1 : K) = 0
      rw [← he, ht, mul_zero]
