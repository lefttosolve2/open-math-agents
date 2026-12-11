import OMAStatements.S_mo_378739

/- Crux. For L : Jet2 2 1 → ℝ given by L(z) = q₀₀ q₁₁ - q₀₁²,
where qᵢⱼ = z.2 0 (pairIndex i j), for every σ : Fin 1 and
every z : Jet4 2 1, euler L σ z = 0. The two mixed summands
each cancel one diagonal summand by symmetry of the fourth jet. -/

open OMA.S_mo_378739
open scoped ContDiff

namespace HessianExample

noncomputable section

def q (i j : Fin 2) (z : Jet2 2 1) : ℝ := z.2 0 (pairIndex i j)

def L (z : Jet2 2 1) : ℝ := q 0 0 z * q 1 1 z - q 0 1 z * q 0 1 z

lemma affine (x v : ℝ) : HasDerivAt (fun t : ℝ => x + t * v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add x

lemma dL (z v : Jet2 2 1) :
    lineDeriv ℝ L z v =
      q 0 0 v * q 1 1 z + q 0 0 z * q 1 1 v -
      (q 0 1 v * q 0 1 z + q 0 1 z * q 0 1 v) := by
  have h (i j : Fin 2) :
      HasDerivAt (fun t : ℝ => q i j (z + t • v)) (q i j v) 0 :=
    affine (q i j z) (q i j v)
  have hd := (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 0 1))).deriv
  simp only [zero_smul, add_zero] at hd
  exact hd

lemma ne₁ : pairIndex (0 : Fin 2) 0 ≠ pairIndex 0 1 := by decide
lemma ne₂ : pairIndex (0 : Fin 2) 0 ≠ pairIndex 1 1 := by decide
lemma ne₃ : pairIndex (0 : Fin 2) 1 ≠ pairIndex 1 1 := by decide
lemma rev : pairIndex (1 : Fin 2) 0 = pairIndex 0 1 := Sym.cons_swap _ _ _

lemma Q00 : partialQ 0 0 0 L = q 1 1 := by
  funext z
  rw [partialQ, dL]
  simp [q, Pi.single_apply, ne₁.symm, ne₂.symm]

lemma Q11 : partialQ 0 1 1 L = q 0 0 := by
  funext z
  rw [partialQ, dL]
  simp [q, Pi.single_apply, ne₂, ne₃]

lemma Q01 : partialQ 0 0 1 L = fun z => -q 0 1 z := by
  funext z
  rw [partialQ, dL]
  simp [q, Pi.single_apply, ne₁, ne₃.symm]
  ring

lemma Q10 : partialQ 0 1 0 L = fun z => -q 0 1 z := by
  rw [← Q01]
  funext z
  simp [partialQ, rev]

lemma P (i : Fin 2) : partialP 0 i L = fun _ => 0 := by
  funext z
  rw [partialP, dL]
  simp [q]

lemma Y (z : Jet2 2 1) : partialY 0 L z = 0 := by
  rw [partialY, dL]
  simp [q]

def r (i j k : Fin 2) (z : Jet3 2 1) : ℝ :=
  z.2 0 (Sym.cons i (pairIndex j k))

lemma Dq (i j k : Fin 2) : total2 i (q j k) = r i j k := by
  funext z
  exact (affine (q j k z.1) (r i j k z)).deriv

lemma Dnegq (i j k : Fin 2) :
    total2 i (fun z => -q j k z) = fun z => -r i j k z := by
  funext z
  exact (affine (q j k z.1) (r i j k z)).neg.deriv

lemma Dr (i j k l : Fin 2) (z : Jet4 2 1) :
    total3 i (r j k l) z = z.2 0 (Sym.cons i (Sym.cons j (pairIndex k l))) := by
  exact (affine (r j k l z.1) (z.2 0 (Sym.cons i (Sym.cons j (pairIndex k l))))).deriv

lemma Dnegr (i j k l : Fin 2) (z : Jet4 2 1) :
    total3 i (fun w => -r j k l w) z = -z.2 0 (Sym.cons i (Sym.cons j (pairIndex k l))) := by
  exact (affine (r j k l z.1) (z.2 0 (Sym.cons i (Sym.cons j (pairIndex k l))))).neg.deriv

lemma swap {n : ℕ} (I : Sym (Fin 2) n) :
    Sym.cons 1 (Sym.cons 0 I) = Sym.cons 0 (Sym.cons 1 I) :=
  Sym.cons_swap _ _ _

lemma euler_zero (σ : Fin 1) (z : Jet4 2 1) : euler L σ z = 0 := by
  have dz (i : Fin 2) (w : Jet3 2 1) : total2 i (fun _ => 0) w = 0 :=
    deriv_const (0 : ℝ) (0 : ℝ)
  rw [Fin.eq_zero σ]
  simp only [euler, Fin.sum_univ_two, Y, P, dz, Q00, Q01, Q10, Q11, Dq, Dnegq,
    Dr, Dnegr, pairIndex, swap]
  ring

lemma smooth_q (i j : Fin 2) : ContDiff ℝ ∞ (q i j) := by
  unfold q
  fun_prop

lemma smooth : ContDiff ℝ ∞ L :=
  ((smooth_q 0 0).mul (smooth_q 1 1)).sub ((smooth_q 0 1).mul (smooth_q 0 1))

lemma QQ (z : Jet2 2 1) : partialQ 0 0 0 (partialQ 0 1 1 L) z = 1 := by
  rw [Q11, partialQ]
  have dq (v : Jet2 2 1) : lineDeriv ℝ (q 0 0) z v = q 0 0 v :=
    (affine (q 0 0 z) (q 0 0 v)).deriv
  rw [dq]
  simp [q]

end

end HessianExample

open HessianExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378739.main) := by
  intro h
  have ho : OrderAtMostTwo (jetDomain (Set.univ : Set (Point 2 1))) L := by
    intro z _ σ r₁ r₂ s₁ s₂
    rw [euler_zero, euler_zero]
  have hg := (h 2 1 Set.univ isOpen_univ L smooth.contDiffOn).mp ho
  have hz : (0 : Jet2 2 1) ∈ jetDomain (Set.univ : Set (Point 2 1)) := Set.mem_univ _
  have bad := (hg 0 hz 0 0).1 0 0 1 1
  rw [QQ] at bad
  exact one_ne_zero bad
