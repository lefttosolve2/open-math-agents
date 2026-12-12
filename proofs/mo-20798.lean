import OMAStatements.S_mo_20798
import Mathlib

/-!
# The coefficient-height transfer

Sum the ideal sieve with a convergent p-series. The ambient count
in F includes lower-degree elements with their minimal polynomials
raised to the relative degree. A Mahler measure comparison shows
that such a polynomial could only come from height O(√X). A quadratic
upper bound for all elements then absorbs the resulting O(X) loss.
Finally partition by the exact generated field.
-/

namespace PrimitiveCounting
open OMA.S_mo_20798 Polynomial Real Module Finset
open scoped IntermediateField
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : K → ℤ[X]} {s c : ℝ}

lemma estimate {F : OMA.S_mo_20798.Sub K} (hs : 1 < s) (d : sieve p F s c) :
    0 < c ∧ ∃ H : ℝ, 0 ≤ H ∧ ∀ x : ℝ, 1 ≤ x → (ambient p F x).Finite ∧
    |((ambient p F x).ncard:ℝ) - c*x^2| ≤ H*x^s := by
  obtain ⟨μ,N,L,v,H,cp,_,hp,mu,z,u⟩ := d
  let w := fun i : ℕ => 1/((i:ℝ)+1)^s
  have sm : Summable w := by
    have j := (summable_nat_add_iff (f:=fun n : ℕ => 1/(n:ℝ)^s) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs)
    simpa [w] using j
  have wp : 0 ≤ ∑' i, w i := tsum_nonneg fun _ => by unfold w;positivity
  refine ⟨cp,H * (∑' i, w i),mul_nonneg hp wp,?_⟩
  intro x hx
  obtain ⟨f,b,l⟩ := u x hx
  have r := b.sub (z.mul_right (x^2))
  have t := (sm.hasSum.mul_left H).mul_right (x^s)
  have q (i : ℕ) :
      |(μ i:ℝ)*L i x - μ i*(v/(N i:ℝ)^2)*x^2| ≤ H*w i*x^s := by
    rw [mul_assoc (μ i:ℝ),←mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mu i)).trans ((l i).trans_eq ?_)
    rw [Real.div_rpow (by linarith) (by positivity)]
    unfold w
    ring
  exact ⟨f,abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (q i)).1) t.neg r,
    hasSum_le (fun i => (abs_le.mp (q i)).2) r t⟩⟩

lemma gen_sub (p : K → ℤ[X]) (F : OMA.S_mo_20798.Sub K) (x : ℝ) : gens p F x ⊆ ambient p F x := by
  rintro a ⟨e,v⟩
  exact ⟨e.le,1,by decide,by rw [one_mul,e],by rwa [pow_one]⟩

lemma split [Fintype (OMA.S_mo_20798.Sub K)] (p : K → ℤ[X]) (x : ℝ)
    (f : ∀ F, (ambient p F x).Finite) :
    (allSmall p x).Finite ∧
      ((allSmall p x).ncard : ℝ) = ∑ F, ((gens p F x).ncard:ℝ) := by
  have eq : allSmall p x = ⋃ F, gens p F x := by
    ext a
    rw [Set.mem_iUnion]
    exact ⟨fun h => ⟨ℚ⟮a⟯,rfl,h⟩,fun ⟨_,h⟩ => h.2⟩
  rw [eq]
  have h (F : OMA.S_mo_20798.Sub K) : (gens p F x).Finite := (f F).subset (gen_sub _ _ _)
  refine ⟨Set.finite_iUnion h,?_⟩
  rw [Set.ncard_iUnion_of_finite h,finsum_eq_sum_of_fintype,Nat.cast_sum]
  intro i j ne
  exact Set.disjoint_left.mpr fun z a b => ne (a.1.symm.trans b.1)

end
end PrimitiveCounting

namespace PrimitiveCounting
open OMA.S_mo_20798 Polynomial Module Real
open scoped IntermediateField
noncomputable section
variable {K : Type} [Field K] [NumberField K] {p : K → ℤ[X]}

def factor (d : ℕ) : ℝ := 2^d * (√((d:ℝ)+1)+1)
lemma fac1 (d : ℕ) : 1 ≤ factor d := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by norm_num)
  · linarith [sqrt_nonneg ((d:ℝ)+1)]

lemma mult (q : ℂ[X]) (r : ℕ) : (q^r).mahlerMeasure = q.mahlerMeasure^r := by
  induction r with
  | zero => rw [pow_zero,pow_zero,mahlerMeasure_one]
  | succ r ih => rw [pow_succ,mahlerMeasure_mul,ih,pow_succ]

lemma shrink (q : ℂ[X]) (d r : ℕ) (hr : 2 ≤ r) (hd : r*q.natDegree ≤ d)
    {x : ℝ} (hx : 1 ≤ x) (h : (q^r).supNorm < x) :
    q.supNorm < factor d * √x := by
  have hq : q.natDegree ≤ d := (Nat.le_mul_of_pos_left _ (by omega : 0 < r)).trans hd
  have up : (q.natDegree.choose (q.natDegree/2):ℝ) ≤ 2^d := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hq)
  have w := mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm (q^r)
  rw [mult,natDegree_pow] at w
  have a : 1 ≤ √((d:ℝ)+1) := by simp
  have b : q.mahlerMeasure^r ≤ √((d:ℝ)+1) * x := by
    refine w.trans (mul_le_mul (sqrt_le_sqrt ?_) h.le (q^r).supNorm_nonneg (sqrt_nonneg _))
    exact add_le_add_left (by exact_mod_cast hd) _
  have v : q.mahlerMeasure^2 ≤ √((d:ℝ)+1) * x := by
    by_cases t : 1 ≤ q.mahlerMeasure
    · exact (pow_le_pow_right₀ t hr).trans b
    exact le_trans (b:=1) (by nlinarith [q.mahlerMeasure_nonneg]) (one_le_mul_of_one_le_of_one_le a hx)
  have u : q.mahlerMeasure < (√((d:ℝ)+1)+1) * √x := by
    apply (pow_lt_pow_iff_left₀ q.mahlerMeasure_nonneg (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_pow,sq_sqrt (by linarith)]
    exact v.trans_lt (mul_lt_mul_of_pos_right (by nlinarith) (by linarith))
  unfold factor
  rw [mul_assoc]
  exact (q.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure.trans
    (mul_le_mul_of_nonneg_right up q.mahlerMeasure_nonneg)).trans_lt
      (mul_lt_mul_of_pos_left u (by positivity))

lemma proper (hp : primitive p) (F : OMA.S_mo_20798.Sub K) {x : ℝ} (hx : 1 ≤ x) :
    ambient p F x ⊆ gens p F x ∪ allSmall p (factor (finrank ℚ F) * √x) := by
  rintro a ⟨u,r,hr,e,b⟩
  by_cases t : r=1
  · subst r
    rw [one_mul] at e
    exact Or.inl ⟨IntermediateField.eq_of_le_of_finrank_eq u e,by rwa [pow_one] at b⟩
  apply Or.inr
  apply shrink _ _ r (by omega) _ hx b
  unfold poly
  rw [←e,←(hp a).2.2.2]
  exact Nat.mul_le_mul_left _ natDegree_map_le
end
end PrimitiveCounting

open OMA.S_mo_20798 PrimitiveCounting Real Module Finset
open scoped IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_20798.main := by
  classical
  intro K _ _ _ p s c hp hs su d
  have each := fun F => estimate hs (d F)
  choose H pos est using fun F => (each F).2
  have finite (x : ℝ) (hx : 1 ≤ x) := fun F => (est F x hx).1
  let M := ∑ F, (c F + H F)
  have mp : 0 ≤ M := sum_nonneg fun F _ => add_nonneg (each F).1.le (pos F)
  have all (x : ℝ) (hx : 1 ≤ x) : ((allSmall p x).ncard:ℝ) ≤ M*x^2 := by
    rw [(PrimitiveCounting.split p x (finite x hx)).2]
    unfold M
    rw [sum_mul]
    apply sum_le_sum
    intro F _
    have u := Set.ncard_le_ncard (gen_sub p F x) (finite x hx F)
    have v := (abs_le.mp (est F x hx).2).2
    have t : x^s ≤ x^2 := by simpa using Real.rpow_le_rpow_of_exponent_le hx su
    linarith [show ((gens p F x).ncard:ℝ) ≤ (ambient p F x).ncard by exact_mod_cast u,
      mul_le_mul_of_nonneg_left t (pos F)]
  let C := fun F => H F + M*(factor (finrank ℚ F))^2
  have cp (F) : 0 ≤ C F := add_nonneg (pos F) (mul_nonneg mp (sq_nonneg _))
  have b (x : ℝ) (hx : 1 ≤ x) (F : OMA.S_mo_20798.Sub K) :
      |((gens p F x).ncard:ℝ) - c F*x^2| ≤ C F*x^s := by
    let r := factor (finrank ℚ F)
    have w := one_le_mul_of_one_le_of_one_le (fac1 (finrank ℚ F)) (show 1 ≤ √x by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx)
    have a := all (r*√x) w
    rw [mul_pow,sq_sqrt (by linarith)] at a
    have h := Set.ncard_le_ncard (gen_sub p F x) (finite x hx F)
    have u := Set.ncard_le_ncard (proper hp F hx) (((finite x hx F).subset (gen_sub p F x)).union
      (PrimitiveCounting.split p _ (finite _ w)).1)
    have v := u.trans (Set.ncard_union_le _ _)
    have h1 : ((gens p F x).ncard:ℝ) ≤ (ambient p F x).ncard := by exact_mod_cast h
    have h2 : ((ambient p F x).ncard:ℝ) ≤ (gens p F x).ncard + ((allSmall p (r*√x)).ncard:ℝ) :=
      by exact_mod_cast v
    have t : x ≤ x^s := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hs.le
    have k := mul_le_mul_of_nonneg_left t (mul_nonneg mp (sq_nonneg r))
    obtain ⟨l,j⟩ := abs_le.mp (est F x hx).2
    change _ ≤ (H F + M*r^2) * x^s
    rw [abs_le]
    have mp2 := mul_nonneg (mul_nonneg mp (sq_nonneg r)) (show 0 ≤ x by linarith)
    constructor <;> linarith
  let T := ∑ F, C F
  have tp : 0 ≤ T := sum_nonneg fun i _ => cp i
  refine ⟨T+1,by linarith,?_⟩
  intro x hx
  have u := PrimitiveCounting.split p x (finite x hx)
  have xp : 0 ≤ x^s := Real.rpow_nonneg (by linarith) _
  refine ⟨u.1,?_,fun F => (b x hx F).trans (mul_le_mul_of_nonneg_right ?_ xp)⟩
  · rw [u.2,sum_mul,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun F _ => b x hx F)).trans ?_)
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) xp
  exact (single_le_sum (fun i _ => cp i) (mem_univ F)).trans (le_add_of_nonneg_right zero_le_one)
