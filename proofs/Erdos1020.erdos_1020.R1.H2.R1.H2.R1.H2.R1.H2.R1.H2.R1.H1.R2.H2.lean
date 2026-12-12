import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# A sharp conditional square bound for three disjoint rows

Let K average over disjoint r-sets. At a member of the family, Kf is at most
r/(2r+1) by the intersecting bound on its complement. Everywhere, its mean
and its degree-one projection follow from the slot identities.

The proof uses the spectrum of K directly on finite sums. The filtration
by vanishing containment moments gives the eigenvalues and orthogonal
splittings. This proves both the intersecting bound used above and the
sharp estimate for the second moment of Kf-cf. Averaging a scalar minorant
then yields the required inequality for any two fixed disjoint rows.
-/

/- # Containment moments for uniform disjoint averaging -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

-- The containment count and inclusion-exclusion calculation are adapted
-- from our earlier Kneser operator calculations for Erdős 1020.
/-- The unnormalized disjoint-set operator takes a containment indicator
to a constant multiple of an avoidance indicator. -/
theorem neighbors_containing {α : Type} [DecidableEq α]
    (B X T : Finset α) (r : ℕ) (inside : X ⊆ B) (test : T ⊆ B) (small : T.card ≤ r) :
    (((B \ X).powersetCard r).filter (T ⊆ ·)).card =
      if Disjoint T X then (B.card-X.card-T.card).choose (r-T.card) else 0 := by
  classical
  by_cases dis : Disjoint T X
  · rw [if_pos dis]
    have sub : T ⊆ B \ X := fun x hx => mem_sdiff.mpr ⟨test hx,fun h => disjoint_left.mp dis hx h⟩
    rw [card_filter_powersetCard_subset T _ r sub small, card_sdiff_of_subset inside]
  · rw [if_neg dis,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro Y hy
    obtain ⟨hY,hT⟩ := mem_filter.mp hy
    exact dis (disjoint_left.mpr fun x hx hX =>
      (mem_sdiff.mp ((mem_powersetCard.mp hY).1 (hT hx))).2 hX)

/-- Inclusion-exclusion expands an avoidance indicator in containment indicators. -/
theorem avoidance {α R : Type} [DecidableEq α] [CommRing R] (T X : Finset α) :
    (if Disjoint T X then (1:R) else 0) =
      ∑ D ∈ T.powerset, if D ⊆ X then (-1 : R)^D.card else 0 := by
  classical
  have keep : T.powerset.filter (· ⊆ X) = (T ∩ X).powerset := by
    ext D
    simp only [mem_filter,mem_powerset,Finset.subset_inter_iff]
  rw [← sum_filter,keep]
  by_cases h : Disjoint T X
  · simp [h,disjoint_iff_inter_eq_empty.mp h]
  · have ne : T ∩ X ≠ ∅ := fun e => h (disjoint_iff_inter_eq_empty.mpr e)
    rw [if_neg h]
    have expanded := Finset.prod_add (fun _ : α => (-1:R)) (fun _ => (1:R)) (T ∩ X)
    simpa [ne] using expanded

noncomputable def neighbors (B : Finset α) (r : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  ∑ Y ∈ B.powersetCard r, if Disjoint X Y then f Y else 0

noncomputable def moment (B : Finset α) (r : ℕ) (f : Finset α → ℝ) (T : Finset α) : ℝ :=
  ∑ X ∈ B.powersetCard r, if T ⊆ X then f X else 0

theorem count_pivot (B Y T : Finset α) (r : ℕ) (hY : Y ∈ B.powersetCard r)
    (sub : T ⊆ B) (le : T.card ≤ r) (w : ℝ) :
    (∑ X ∈ B.powersetCard r, if T ⊆ X then (if Disjoint X Y then w else 0) else 0) =
      ((B.card-r-T.card).choose (r-T.card) : ℝ) * (if Disjoint T Y then 1 else 0) * w := by
  classical
  let P := (B.powersetCard r).filter (fun X => T ⊆ X ∧ Disjoint X Y)
  have eq : P = ((B \ Y).powersetCard r).filter (T ⊆ ·) := by
    ext X
    simp only [P,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨xb,xc⟩,tx,dis⟩
      exact ⟨⟨fun x hx => mem_sdiff.mpr ⟨xb hx,fun hy => disjoint_left.mp dis hx hy⟩,xc⟩,tx⟩
    · rintro ⟨⟨xb,xc⟩,tx⟩
      exact ⟨⟨xb.trans sdiff_subset,xc⟩,tx,disjoint_left.mpr fun x hx => (mem_sdiff.mp (xb hx)).2⟩
  have id (X : Finset α) : (if T ⊆ X then (if Disjoint X Y then w else 0) else 0) =
      if T ⊆ X ∧ Disjoint X Y then w else 0 := by split_ifs <;> tauto
  simp_rw [id]
  rw [← sum_filter]
  change (∑ _X ∈ P, w) = _
  rw [sum_const, nsmul_eq_mul,eq,
    neighbors_containing B Y T r (mem_powersetCard.mp hY).1 sub le,(mem_powersetCard.mp hY).2]
  by_cases h : Disjoint T Y <;> simp [h]

theorem moment_neighbors (B T : Finset α) (r : ℕ) (f : Finset α → ℝ)
    (sub : T ⊆ B) (le : T.card ≤ r) :
    moment B r (neighbors B r f) T =
      ((B.card-r-T.card).choose (r-T.card) : ℝ) *
      ∑ D ∈ T.powerset, (-1 : ℝ)^D.card * moment B r f D := by
  classical
  have expand (Y : Finset α) :
      (if Disjoint T Y then (1:ℝ) else 0) =
      ∑ D ∈ T.powerset, if D ⊆ Y then (-1:ℝ)^D.card else 0 := by
    exact avoidance T Y
  unfold moment neighbors
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  rw [sum_congr rfl (fun Y hY => count_pivot B Y T r hY sub le (f Y))]
  simp_rw [mul_assoc,← mul_sum,expand,sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  rw [mul_sum]
  apply sum_congr rfl
  intro Y hY
  by_cases h : D ⊆ Y <;> simp [h]

/-- Uniform disjoint averaging. -/
noncomputable def walk (B : Finset α) (r : ℕ) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  neighbors B r f X / ((B.card-r).choose r : ℝ)

noncomputable def eig (m r j : ℕ) : ℝ :=
  (-1:ℝ)^j * ((m-r-j).choose (r-j) : ℝ) / ((m-r).choose r : ℝ)

def high (B : Finset α) (r j : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ T ⊆ B, #T < j → moment B r f T = 0

noncomputable def dot (B : Finset α) (r : ℕ) (f g : Finset α → ℝ) : ℝ :=
  ∑ X ∈ B.powersetCard r, f X*g X

noncomputable def diff (B : Finset α) (r : ℕ) (a : ℝ) (f : Finset α → ℝ)
    (X : Finset α) : ℝ := walk B r f X - a * f X

omit [DecidableEq α] in
theorem dot_symm (B : Finset α) (r : ℕ) (f g : Finset α → ℝ) :
    dot B r f g = dot B r g f := by
  unfold dot
  exact sum_congr rfl (fun X _ => mul_comm _ _)

theorem dot_walk (B : Finset α) (r : ℕ) (f g : Finset α → ℝ) :
    dot B r (walk B r f) g = dot B r f (walk B r g) := by
  simp only [dot, walk, neighbors, sum_div, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro X _
  apply sum_congr rfl
  intro Y _
  by_cases h : Disjoint Y X
  · simp only [if_pos h, if_pos h.symm]
    ring
  · have nh : ¬ Disjoint X Y := fun hxy => h hxy.symm
    simp [h,nh]

theorem walk_add_mul (B : Finset α) (r : ℕ) (a : ℝ)
    (f g : Finset α → ℝ) (X : Finset α) :
    walk B r (fun Y => f Y + a*g Y) X = walk B r f X + a*walk B r g X := by
  simp only [walk, neighbors, ite_add_zero, sum_add_distrib, add_div, mul_div_assoc',
    mul_sum, mul_ite, mul_zero]
  
theorem moment_add_mul (B : Finset α) (r : ℕ) (a : ℝ)
    (f g : Finset α → ℝ) (T : Finset α) :
    moment B r (fun Y => f Y + a*g Y) T = moment B r f T + a*moment B r g T := by
  simp only [moment, ite_add_zero, sum_add_distrib, mul_sum, mul_ite, mul_zero]

theorem high_step {B : Finset α} {r j : ℕ} {f : Finset α → ℝ}
    (h : high B r j f) (hj : j ≤ r) : high B r (j+1) (diff B r (eig B.card r j) f) := by
  classical
  intro T ht lt
  have le : #T ≤ j := Nat.le_of_lt_succ lt
  have htop : (∑ U ∈ T.powerset, (-1 : ℝ)^U.card * moment B r f U)
      = (-1:ℝ)^T.card * moment B r f T := by
    refine sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl) ?_
    intro U hu ne
    have ut := mem_powerset.mp hu
    rw [h U (ut.trans ht) ((card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ut,ne⟩)).trans_le le),
      mul_zero]
  have hn := moment_neighbors B T r f ht (le.trans hj)
  rw [htop] at hn
  have calcM : moment B r (diff B r (eig B.card r j) f) T =
      moment B r (neighbors B r f) T / ((B.card-r).choose r : ℝ)
        - eig B.card r j * moment B r f T := by
    simp only [moment,diff,walk,sum_div,mul_sum]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro X _
    by_cases hx : T ⊆ X <;> simp [hx]
  rw [calcM,hn]
  rcases le.eq_or_lt with e|l
  · subst j
    unfold eig
    ring
  · rw [h T ht l]
    ring

theorem high_last {B : Finset α} {r : ℕ} {f : Finset α → ℝ}
    (h : high B r (r+1) f) (X : Finset α) (hx : X ∈ B.powersetCard r) : f X = 0 := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have eq : moment B r f X = f X := by
    unfold moment
    rw [sum_eq_single_of_mem X hx]
    · simp
    · intro Y hy ne
      exact if_neg fun hxy => ne (eq_of_subset_of_card_le hxy
        (le_of_eq ((mem_powersetCard.mp hy).2.trans sz.symm))).symm
  exact eq.symm.trans (h X sub (by omega))

end Erdos1020.TripleSpectrum

/- # The disjointness coefficients decrease in absolute value -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem eig_abs (m r j : ℕ) :
    |eig m r j| = ((m-r-j).choose (r-j) : ℝ) / ((m-r).choose r : ℝ) := by
  simp [eig, abs_div, abs_mul, abs_pow]

theorem eig_zero (m r : ℕ) (hm : 2*r ≤ m) : eig m r 0 = 1 := by
  have p : ((m-r).choose r : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (by omega : r ≤ m-r)).ne'
  simp [eig,p]

/-- Each step of the spectrum alternates the sign and shrinks the magnitude. -/
theorem eig_next {m r j : ℕ} (hm : 2*r < m) (hj : j < r) :
    eig m r (j+1) = - eig m r j * ((r-j : ℕ) : ℝ) / ((m-r-j : ℕ) : ℝ) := by
  have a : m-r-j-1+1 = m-r-j := by omega
  have b : r-j-1+1 = r-j := by omega
  have k := Nat.add_one_mul_choose_eq (m-r-j-1) (r-j-1)
  rw [a,b] at k
  have e : ((m-r-j : ℕ) : ℝ) * ((m-r-j-1).choose (r-j-1) : ℝ) =
      ((m-r-j).choose (r-j) : ℝ)*((r-j : ℕ) : ℝ) := by exact_mod_cast k
  have h : ((m-r-j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-r-j ≠ 0 by omega)
  rw [eq_div_iff h]
  unfold eig
  rw [← Nat.sub_sub, ← Nat.sub_sub, pow_succ]
  linear_combination - ((-1:ℝ)^j / ((m-r).choose r : ℝ)) * e

theorem eig_strict {m r i j : ℕ} (hm : 2*r < m) (ij : i < j) (jr : j ≤ r) :
    |eig m r j| < |eig m r i| := by
  rw [eig_abs,eig_abs]
  have p : (0:ℝ) < ((m-r).choose r : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : r ≤ m-r)
  apply div_lt_div_of_pos_right _ p
  suffices (m-r-j).choose (r-j) < (m-r-i).choose (r-i) by exact_mod_cast this
  induction j, ij using Nat.le_induction with
  | base =>
    rw [Nat.succ_eq_add_one, ← Nat.sub_sub, ← Nat.sub_sub]
    have h := Nat.choose_succ_succ' (m-r-i-1) (r-i-1)
    rw [show m-r-i-1+1 = m-r-i by omega, show r-i-1+1 = r-i by omega] at h
    have := Nat.choose_pos (by omega : r-i ≤ m-r-i-1)
    omega
  | succ j _ ih =>
    specialize ih (by omega)
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    have h := Nat.choose_succ_succ' (m-r-j-1) (r-j-1)
    rw [show m-r-j-1+1 = m-r-j by omega, show r-j-1+1 = r-j by omega] at h
    omega

end Erdos1020.TripleSpectrum

/- # Split off the first nonzero containment level without matrix theory -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem diff_orth {B : Finset α} {r : ℕ} {a : ℝ} (v g : Finset α → ℝ)
    (hv : ∀ X ∈ B.powersetCard r, walk B r v X = a*v X) :
    dot B r v (diff B r a g) = 0 := by
  have he : dot B r v (walk B r g) = a * dot B r v g := by
    rw [← dot_walk]
    unfold dot
    rw [mul_sum]
    refine sum_congr rfl fun X hX => ?_
    rw [hv X hX,mul_assoc]
  unfold dot at he ⊢
  simp only [diff,mul_sub,sum_sub_distrib]
  rw [he,mul_sum,sub_eq_zero]
  exact sum_congr rfl fun X _ => by ring

theorem diff_iter (B : Finset α) (r : ℕ) (a b : ℝ) (ne : a ≠ b)
    (g : Finset α → ℝ) :
    diff B r a (fun X => g X + (a-b)⁻¹ * diff B r a g X) =
      (fun X => 0 + (a-b)⁻¹ * diff B r b (diff B r a g) X) := by
  funext X
  rw [diff,walk_add_mul]
  simp only [diff]
  have := sub_ne_zero.mpr ne
  field_simp
  ring

/-- Eliminate moments above level j one at a time. The correction made in
each step is orthogonal to every eigenfunction at the j-th eigenvalue. -/
theorem peel {B : Finset α} {r j : ℕ} (size : 2*r < B.card)
    (hj : j ≤ r) (f : Finset α → ℝ) (hf : high B r j f) :
    ∃ g : Finset α → ℝ,
      (∀ X ∈ B.powersetCard r, walk B r g X = eig B.card r j * g X) ∧
      high B r (j+1) (fun X => f X - g X) ∧
      dot B r g (fun X => f X - g X) = 0 := by
  let a := eig B.card r j
  have evolve : ∀ k, j+1 ≤ k → k ≤ r+1 →
      ∃ g : Finset α → ℝ,
        high B r k (diff B r a g) ∧
        high B r (j+1) (fun X => f X - g X) ∧
        ∀ v, (∀ X ∈ B.powersetCard r, walk B r v X = a*v X) →
          dot B r v (fun X => f X - g X) = 0 := by
    intro k le
    induction k, le using Nat.le_induction with
    | base =>
      intro _
      refine ⟨f,high_step hf hj,?_,?_⟩
      · intro T _ _
        simp [moment]
      · intro v _
        simp [dot]
    | succ k hlow ih =>
      intro hi
      obtain ⟨g,hg,hflat,horth⟩ := ih (by omega)
      let b := eig B.card r k
      have ne : a ≠ b := fun h => (eig_strict size hlow (by omega)).ne
        (congrArg abs h.symm)
      let q := (a-b)⁻¹
      let w := diff B r a g
      refine ⟨fun X => g X + q*w X, ?_, ?_, ?_⟩
      · rw [show diff B r a (fun X => g X + q*w X) =
          (fun X => 0 + q*diff B r b w X) from diff_iter B r a b ne g]
        intro T ht lt
        have hs : high B r (k+1) (diff B r b w) := high_step hg (by omega)
        rw [moment_add_mul B r q (fun _ => 0) (diff B r b w),hs T ht lt]
        simp [moment]
      · intro T ht lt
        have e : (fun X => f X - (g X + q*w X)) =
            (fun X => (f X-g X) + (-q)*w X) := by ext; ring
        rw [e,moment_add_mul B r (-q) (fun X => f X - g X) w, hflat T ht lt,
          show moment B r w T = 0 from hg T ht (by omega)]
        ring
      · intro v hv
        have e : dot B r v (fun X => f X - (g X + q*w X)) =
            dot B r v (fun X => f X-g X) - q*dot B r v w := by
          unfold dot
          rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun X _ => by ring
        rw [e,horth v hv,show dot B r v w = 0 from diff_orth v g hv]
        ring
  obtain ⟨g,hg,hf',he⟩ := evolve (r+1) (by omega) le_rfl
  have ev : ∀ X ∈ B.powersetCard r, walk B r g X = a*g X :=
    fun X hx => sub_eq_zero.mp (high_last hg X hx)
  exact ⟨g,ev,hf',he g ev⟩

end Erdos1020.TripleSpectrum

/- # Quadratic spectral inequalities on the slice -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

noncomputable def energy (B : Finset α) (r : ℕ) (a b c : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ X ∈ B.powersetCard r, (a*(walk B r f X)^2 + b*f X*walk B r f X + c*f X^2)

theorem walk_sub (B : Finset α) (r : ℕ) (f g : Finset α → ℝ) (X : Finset α) :
    walk B r (fun Y => f Y-g Y) X = walk B r f X - walk B r g X := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using walk_add_mul B r (-1) f g X

theorem energy_split {B : Finset α} {r : ℕ} (a b c t : ℝ) (f g : Finset α → ℝ)
    (hg : ∀ X ∈ B.powersetCard r, walk B r g X = t*g X)
    (ho : dot B r g (fun X => f X-g X) = 0) :
    energy B r a b c f =
       (a*t^2+b*t+c) * dot B r g g + energy B r a b c (fun X => f X-g X) := by
  let h := fun X => f X-g X
  have e : dot B r g (walk B r h) = 0 := by
    rw [← dot_walk]
    calc
      _ = t * dot B r g h := by
        unfold dot
        rw [mul_sum]
        exact sum_congr rfl fun X hx => by rw [hg X hx,mul_assoc]
      _ = 0 := by rw [show dot B r g h = 0 from ho, mul_zero]
  have id : energy B r a b c f =
       (a*t^2+b*t+c) * dot B r g g + energy B r a b c h +
       (2*a*t+b) * dot B r g (walk B r h) + (b*t+2*c) * dot B r g h := by
    unfold energy dot
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun X hx => ?_
    dsimp only [h]
    rw [walk_sub,hg X hx]
    ring
  rw [id,e,show dot B r g h = 0 from ho,mul_zero,mul_zero,add_zero,add_zero]

theorem energy_nonpos {B : Finset α} {r : ℕ} (size : 2*r < B.card)
    (a b c : ℝ) {d : ℕ} (hd : d ≤ r+1)
    (he : ∀ j, d ≤ j → j ≤ r →
      a*(eig B.card r j)^2 + b*eig B.card r j + c ≤ 0)
    (f : Finset α → ℝ) (hf : high B r d f) : energy B r a b c f ≤ 0 := by
  induction hd using Nat.decreasingInduction generalizing f with
  | self =>
    have e : energy B r a b c f = 0 := by
      unfold energy
      apply sum_eq_zero
      intro X hX
      have wz : walk B r f X = 0 := by
        have z : neighbors B r f X = 0 := by
          unfold neighbors
          exact sum_eq_zero fun Y hY => by simp [high_last hf Y hY]
        rw [walk,z,zero_div]
      simp [wz,high_last hf X hX]
    exact e.le
  | of_succ i hi ih =>
    have ir : i ≤ r := by omega
    obtain ⟨g,hg,hflat,horth⟩ := peel size ir f hf
    rw [energy_split a b c _ f g hg horth]
    refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg (he i le_rfl ir) ?_) ?_
    · exact sum_nonneg fun X _ => mul_self_nonneg _
    · exact ih (fun j h1 h2 => he j (by omega) h2) _ hflat

end Erdos1020.TripleSpectrum

/- # The sharp interval for the eigenvalues after degree one -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem eig_one {m r : ℕ} (hm : 2*r < m) (hr : 1 ≤ r) :
    eig m r 1 = - (r:ℝ) / ((m-r : ℕ) : ℝ) := by
  simpa only [eig_zero m r hm.le,Nat.sub_zero,neg_mul,one_mul] using
    eig_next (j:=0) hm (by omega)

theorem eig_tail {m r j i : ℕ} (hm : 2*r < m) (ij : i ≤ j) (jr : j ≤ r) :
    |eig m r j| ≤ |eig m r i| := by
  rcases ij.eq_or_lt with e|lt
  · rw [e]
  · exact (eig_strict hm lt jr).le

theorem eig_limits {m r : ℕ} (hr : 3 ≤ r) (hm : m = 3*r+1) :
    let b := (r:ℝ)/(2*r+1)
    let e := ((r:ℝ)-1)/(4*r+2)
    let g := e*(r-2)/(2*r-1)
    eig m r 1 = -b ∧ eig m r 2 = e ∧ eig m r 3 = -g ∧ 0 ≤ e ∧ g ≤ e := by
  intro b e g
  have a : (3:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < (2:ℝ)*r-1 := by linarith
  have sz : 2*r < m := by omega
  have first : eig m r 1 = -b := by
    rw [eig_one sz (by omega),show m-r = 2*r+1 by omega]
    simp [b,neg_div]
  have second : eig m r 2 = e := by
    rw [eig_next (j:=1) sz (by omega),first,show m-r-1 = 2*r by omega,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    dsimp only [e,b]
    have : 0 < (r:ℝ) := by linarith
    field_simp
    ring
  have third : eig m r 3 = -g := by
    rw [eig_next (j:=2) sz (by omega),second,show m-r-2 = 2*r-1 by omega,
      Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ 2*r),
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    unfold g
    ring
  have he : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  refine ⟨first,second,third,he,?_⟩
  exact (div_le_iff₀ p).mpr (mul_le_mul_of_nonneg_left (by linarith) he)

theorem band {B : Finset α} {r : ℕ} (hr : 3 ≤ r) (hm : B.card = 3*r+1)
    (f : Finset α → ℝ) (hf : high B r 2 f) :
    let e := ((r:ℝ)-1)/(4*r+2)
    let g := e*(r-2)/(2*r-1)
    let c := (e-g)/2
    let a := (e+g)/2
    energy B r 1 (-2*c) (c^2-a^2) f ≤ 0 := by
  intro e g c a
  obtain ⟨_,h2,h3,he,hge⟩ := eig_limits hr hm
  have sz : 2*r < B.card := by omega
  have hg : 0 ≤ g := by
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    exact div_nonneg (mul_nonneg he (by linarith)) (by linarith)
  apply energy_nonpos sz _ _ _ (by omega) _ f hf
  intro j le jr
  have eq : 1*(eig B.card r j)^2+ -2*c*eig B.card r j+(c^2-a^2) =
      (eig B.card r j-e)*(eig B.card r j+g) := by dsimp only [c,a]; ring
  rw [eq]
  rcases le.eq_or_lt with je|jl
  · rw [← je,h2,show ((r:ℝ)-1)/(4*r+2) = e from rfl,sub_self,zero_mul]
  · have v := eig_tail sz (show 3 ≤ j by omega) jr
    rw [h3,abs_neg, abs_of_nonneg hg] at v
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((abs_le.mp v).2.trans hge))
      (neg_le_iff_add_nonneg.mp (abs_le.mp v).1)

end Erdos1020.TripleSpectrum

/- # Remove the mean on an arbitrary uniform layer -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem neigh_row (B : Finset α) (r : ℕ) (f : Finset α → ℝ) (X : Finset α) :
    neighbors B r f X = ∑ Y ∈ (B \ X).powersetCard r, f Y := by
  unfold neighbors
  rw [← sum_filter]
  have eq : (B.powersetCard r).filter (Disjoint X) = (B \ X).powersetCard r := by
    ext Y
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    rw [disjoint_comm]
    tauto
  rw [eq]

theorem walk_row {B X : Finset α} {r : ℕ} (hx : X ∈ B.powersetCard r)
    (f : Finset α → ℝ) :
    walk B r f X = (∑ Y ∈ (B \ X).powersetCard r, f Y) / (#((B \ X).powersetCard r) : ℝ) := by
  rw [walk,neigh_row,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp hx).1,
    (mem_powersetCard.mp hx).2]

theorem degree_pos {B X : Finset α} {r : ℕ} (hm : 2*r ≤ B.card)
    (hx : X ∈ B.powersetCard r) : 0 < (#((B \ X).powersetCard r) : ℝ) := by
  rw [card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp hx).1,
    (mem_powersetCard.mp hx).2]
  exact_mod_cast Nat.choose_pos (by omega : r ≤ B.card-r)

theorem walk_const {B X : Finset α} {r : ℕ} (hm : 2*r ≤ B.card)
    (hx : X ∈ B.powersetCard r) (c : ℝ) :
    walk B r (fun _ => c) X = 1*c := by
  rw [walk_row hx, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (degree_pos hm hx).ne',
    one_mul]

theorem high_one {B : Finset α} {r : ℕ} (f : Finset α → ℝ)
    (hz : ∑ X ∈ B.powersetCard r, f X = 0) : high B r 1 f := by
  intro T _ hT
  have ht : T = ∅ := card_eq_zero.mp (by omega)
  simpa [moment,ht] using hz

omit [DecidableEq α] in
theorem centered {B : Finset α} {r : ℕ} {μ : ℝ} (f : Finset α → ℝ)
    (hf : ∑ X ∈ B.powersetCard r, f X = (#(B.powersetCard r) : ℝ)*μ) :
    ∑ X ∈ B.powersetCard r, (f X-μ) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hf,sub_self]

theorem mean_split {B : Finset α} {r : ℕ} (hm : 2*r ≤ B.card)
    (a b c μ : ℝ) (f : Finset α → ℝ)
    (hf : ∑ X ∈ B.powersetCard r, f X = (#(B.powersetCard r) : ℝ)*μ) :
    energy B r a b c f =
    (a+b+c) * ((#(B.powersetCard r) : ℝ)*μ^2) + energy B r a b c (fun X => f X-μ) := by
  have orth : dot B r (fun _ => μ) (fun X => f X-μ) = 0 := by
    rw [dot,← mul_sum,centered f hf,mul_zero]
  rw [energy_split a b c 1 f (fun _ => μ) (fun _ hx => walk_const hm hx μ) orth]
  simp only [dot, mul_one, sum_const, nsmul_eq_mul, sq]

end Erdos1020.TripleSpectrum

/- # Intersecting families on a complement of size 2r+1 -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

noncomputable def hit (F : Finset (Finset α)) (X : Finset α) : ℝ :=
  if X ∈ F then 1 else 0

theorem hit_sq (F : Finset (Finset α)) (X : Finset α) : hit F X ^ 2 = hit F X := by
  unfold hit
  split <;> norm_num

theorem intersecting_bound {B : Finset α} {r : ℕ} (hr : 1 ≤ r) (hm : #B = 2*r+1)
    (F : Finset (Finset α))
    (h : ∀ X ∈ B.powersetCard r, X ∈ F → ∀ Y ∈ B.powersetCard r, Y ∈ F →
      ¬ Disjoint X Y) :
    ((∑ X ∈ B.powersetCard r, hit F X) / (#(B.powersetCard r) : ℝ)) ≤
      (r:ℝ)/(2*r+1) := by
  let x := (∑ X ∈ B.powersetCard r, hit F X) / (#(B.powersetCard r) : ℝ)
  let b := (r:ℝ)/(r+1)
  have pos : 0 < (#(B.powersetCard r) : ℝ) := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos (by omega : r ≤ #B)
  have hx : (∑ X ∈ B.powersetCard r, hit F X) = (#(B.powersetCard r) : ℝ)*x :=
    (mul_div_cancel₀ _ pos.ne').symm
  have sz : 2*r < #B := by omega
  have lo : ∀ j, 1 ≤ j → j ≤ r →
      0*(eig #B r j)^2+ -1*eig #B r j + -b ≤ 0 := by
    intro j le jr
    have v := eig_tail sz le jr
    rw [eig_one sz hr,show #B-r = r+1 by omega,Nat.cast_add,Nat.cast_one,neg_div,
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/(r+1))] at v
    have l : -b ≤ eig #B r j := (abs_le.mp v).1
    linarith
  have hy := energy_nonpos sz 0 (-1) (-b) (Nat.succ_le_succ (Nat.zero_le r)) lo _
    (high_one _ (centered _ hx))
  have val : energy B r 0 (-1) (-b) (hit F) = -b * ((#(B.powersetCard r) : ℝ)*x) := by
    rw [← hx,mul_sum]
    apply sum_congr rfl
    intro X hX
    rw [hit_sq]
    by_cases hxF : X ∈ F
    · have z : neighbors B r (hit F) X = 0 := by
        unfold neighbors
        apply sum_eq_zero
        intro Y hY
        by_cases hyF : Y ∈ F
        · exact if_neg (h X hX hxF Y hY hyF)
        · simp [hit,hyF]
      rw [walk,z,zero_div]
      ring
    · simp [hit,hxF]
  rw [mean_split sz.le _ _ _ x _ hx] at val
  change x ≤ _
  by_contra! bad
  have px : 0 < x := lt_of_le_of_lt (by positivity) bad
  have lt : 0 < (1+b)*x-b := by
    have hb := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)*r+1)).mp bad
    dsimp only [b]
    field_simp
    linarith
  have p := mul_pos (mul_pos pos px) lt
  linarith

end Erdos1020.TripleSpectrum

/- # Use the absence of a third disjoint member -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

open FinsetFamily

theorem triple_absent {n r : ℕ} (hr : 1 ≤ r) (F : Finset (Finset (Fin n)))
    (hF : ∀ E ∈ F, #E = r) (hm : ¬ F.HasHypergraphMatching 3)
    {X Y Z : Finset (Fin n)} (hx : X ∈ F) (hy : Y ∈ F) (hz : Z ∈ F)
    (xy : Disjoint X Y) (xz : Disjoint X Z) : ¬ Disjoint Y Z := by
  intro yz
  have sep : ∀ A ∈ F, ∀ B, Disjoint A B → A ≠ B := by
    rintro A ha _ hd rfl
    have := hF A ha
    rw [disjoint_self_iff_empty] at hd
    rw [hd,card_empty] at this
    omega
  have hxy := sep X hx _ xy
  have hxz := sep X hx _ xz
  have hyz := sep Y hy _ yz
  apply hm
  refine ⟨{X,Y,Z},?_,?_,?_⟩
  · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  · simp [hxy,hxz,hyz]
  · intro U hu V hv uv
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (uv rfl).elim | assumption | exact xy.symm | exact xz.symm | exact yz.symm

/-- Conditional disjoint density, bounded by the intersecting estimate at each hit. -/
theorem bounds {n r : ℕ} (hr : 1 ≤ r) (hn : n = 3*r+1) (F : Finset (Finset (Fin n)))
    (hF : ∀ E ∈ F, #E = r) (hm : ¬ F.HasHypergraphMatching 3)
    {X : Finset (Fin n)} (hx : X ∈ univ.powersetCard r) :
    let T := walk univ r (hit F) X
    hit F X ∈ ({0,1} : Set ℝ) ∧ 0 ≤ T ∧ T ≤ 1 ∧ hit F X*T ≤ (r:ℝ)/(2*r+1) := by
  intro T
  have cn : #(univ : Finset (Fin n)) = n := by simp
  have hc : #(univ \ X) = 2*r+1 := by
    rw [card_sdiff_of_subset (subset_univ _),cn,(mem_powersetCard.mp hx).2]
    omega
  have pos := degree_pos (by omega) hx
  have eq : T = _ := walk_row hx (hit F)
  rw [eq]
  refine ⟨?_,div_nonneg (sum_nonneg ?_) pos.le,(div_le_iff₀ pos).mpr ?_,?_⟩
  · unfold hit
    split <;> simp
  · intro Y _
    unfold hit
    split <;> norm_num
  · rw [one_mul]
    calc
      _ ≤ ∑ _Y ∈ (univ \ X).powersetCard r, (1:ℝ) := by
        refine sum_le_sum fun Y _ => ?_
        unfold hit
        split <;> norm_num
      _ = _ := by simp
  · by_cases mem : X ∈ F
    · rw [show hit F X = 1 from if_pos mem,one_mul]
      apply intersecting_bound hr hc
      intro Y hY fy Z hZ fz
      exact triple_absent hr F hF hm mem fy fz
        (disjoint_sdiff.mono_right (mem_powersetCard.mp hY).1)
        (disjoint_sdiff.mono_right (mem_powersetCard.mp hZ).1)
    · rw [show hit F X = 0 from if_neg mem,zero_mul]
      positivity

end Erdos1020.TripleSpectrum

/- # Uniform row and conditional row orbits -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support

variable [Fintype α]

/-- The count of permutations in the stabilizer is positive and independent of
the image. We use the multiplicity lemma from the parent reduction. -/
theorem orbit {r : ℕ} (A : Finset α) (ha : #A = r) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Finset α → ℝ,
      ∑ π : Equiv.Perm α, f (A.map π.toEmbedding) =
        c * ∑ X ∈ univ.powersetCard r, f X := by
  classical
  let e := fun π : Equiv.Perm α => A.map π.toEmbedding
  let Z := fun (X : Finset α) => univ.filter (fun π : Equiv.Perm α => e π = X)
  have hc : 0 < #(Z A) := by
    apply card_pos.mpr
    refine ⟨Equiv.refl α,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [e]
  refine ⟨(#(Z A) : ℝ),by positivity,?_⟩
  intro f
  have belong : ∀ π ∈ (univ : Finset (Equiv.Perm α)), e π ∈ univ.powersetCard r :=
    fun π _ => mem_powersetCard.mpr ⟨subset_univ _,by simp [e,ha]⟩
  rw [← sum_fiberwise_of_maps_to belong (fun π => f (e π)),mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have card : #(Z X) = #(Z A) := D_cnt_eq A X A ((mem_powersetCard.mp hX).2.trans ha.symm)
  rw [← card,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun π hπ => congrArg f (mem_filter.mp hπ).2

theorem move_off {A B C : Finset α} (hb : Disjoint A B) (hc : Disjoint A C)
    (hs : #B = #C) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = A ∧ B.map σ.toEmbedding = C := by
  let p := fun x => x ∉ A
  have b : (B.subtype p).map (Function.Embedding.subtype p) = B :=
    subtype_map_of_mem fun _ hy h => disjoint_left.mp hb h hy
  have c : (C.subtype p).map (Function.Embedding.subtype p) = C :=
    subtype_map_of_mem fun _ hy h => disjoint_left.mp hc h hy
  have e : #(B.subtype p) = #(C.subtype p) := by
    rw [← card_map (f:=Function.Embedding.subtype p) (s:=B.subtype p),
      ← card_map (f:=Function.Embedding.subtype p) (s:=C.subtype p),b,c,hs]
  obtain ⟨τ,ht⟩ := D_exists_perm _ _ e
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype τ
  refine ⟨σ,?_,?_⟩
  · apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    change σ a ∈ A
    rw [show σ a = a from Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr ha)]
    exact ha
  · have it : (Function.Embedding.subtype p).trans σ.toEmbedding =
        τ.toEmbedding.trans (Function.Embedding.subtype p) := by
      ext x
      exact Equiv.Perm.ofSubtype_apply_coe τ x
    rw [← b,map_map,it,← map_map,ht,c]

end Erdos1020.TripleSpectrum

/- # Disintegrate permutation averages over disjoint pairs -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

variable [Fintype α]

theorem remap {A B C : Finset α} (hb : Disjoint A B) (hc : Disjoint A C) (hs : #B = #C)
    (Φ : Finset α → Finset α → ℝ) :
    (∑ π : Equiv.Perm α, Φ (A.map π.toEmbedding) (C.map π.toEmbedding)) =
      ∑ π : Equiv.Perm α, Φ (A.map π.toEmbedding) (B.map π.toEmbedding) := by
  obtain ⟨σ,ha,hb'⟩ := move_off hb hc hs
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => ?_
  calc
    _ = Φ ((A.map σ.toEmbedding).map π.toEmbedding)
        ((B.map σ.toEmbedding).map π.toEmbedding) := by rw [ha,hb']
    _ = _ := by rw [map_map,map_map]; rfl

/-- Conditional on the image of row A, row B is uniform on disjoint rows. -/
theorem conditional {r : ℕ} {A B : Finset α} (ha : #A = r) (hb : #B = r)
    (hd : Disjoint A B) (Φ : Finset α → Finset α → ℝ) :
    (∑ π : Equiv.Perm α, Φ (A.map π.toEmbedding) (B.map π.toEmbedding)) =
      ∑ π : Equiv.Perm α, walk univ r (Φ (A.map π.toEmbedding)) (A.map π.toEmbedding) := by
  let C := (univ \ A).powersetCard r
  have hc : B ∈ C := mem_powersetCard.mpr
    ⟨subset_sdiff.mpr ⟨subset_univ B,hd.symm⟩,hb⟩
  have pos : (0:ℝ) < #C := by exact_mod_cast card_pos.mpr ⟨B,hc⟩
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = ∑ X ∈ C, ∑ π : Equiv.Perm α, Φ (A.map π.toEmbedding) (X.map π.toEmbedding) := by
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun X hx => ?_
      obtain ⟨s,z⟩ := mem_powersetCard.mp hx
      exact (remap hd (subset_sdiff.mp s).2.symm (hb.trans z.symm) Φ).symm
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun π _ => ?_
      have hX : A.map π.toEmbedding ∈ univ.powersetCard r :=
        mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,ha]⟩
      have eq : (univ \ A.map π.toEmbedding).powersetCard r =
          C.map (mapEmbedding π.toEmbedding).toEmbedding := by
        unfold C
        rw [← powersetCard_map,Finset.map_sdiff,map_univ_equiv]
      rw [walk_row hX,eq,card_map,mul_div_cancel₀ _ pos.ne',sum_map]
      rfl

end Erdos1020.TripleSpectrum

/- # First moments of a linear score -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

noncomputable def score (l : α → ℝ) (X : Finset α) : ℝ := ∑ i ∈ X, l i

theorem score_dot (B : Finset α) (r : ℕ) (l : α → ℝ) (f : Finset α → ℝ) :
    dot B r (score l) f = ∑ i ∈ B, l i * moment B r f {i} := by
  simp only [dot,score,moment,mul_sum,sum_mul,singleton_subset_iff]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  rw [← sum_subset (mem_powersetCard.mp hx).1
    (f:=fun i => l i * (if i ∈ X then f X else 0)) (fun i _ hi => by simp [hi])]
  exact sum_congr rfl fun i hi => by rw [if_pos hi]

theorem const_single {B : Finset α} {r : ℕ} (hr : 1 ≤ r)
    {i : α} (hi : i ∈ B) (c : ℝ) :
    moment B r (fun _ => c) {i} = ((B.card-1).choose (r-1) : ℝ)*c := by
  unfold moment
  rw [← sum_filter,sum_const,nsmul_eq_mul,
    card_filter_powersetCard_subset _ B r (singleton_subset_iff.mpr hi)
      (by rwa [card_singleton]),card_singleton]

theorem score_sum (B : Finset α) {r : ℕ} (hr : 1 ≤ r) (l : α → ℝ) :
    ∑ X ∈ B.powersetCard r, score l X =
      ((B.card-1).choose (r-1) : ℝ) * ∑ i ∈ B, l i := by
  simpa only [dot,mul_one] using
    (score_dot B r l (fun _ => 1)).trans (show
        (∑ i ∈ B, l i * moment B r (fun _ => 1) {i}) = _ by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [const_single hr hi, mul_one,mul_comm])

theorem score_single {B : Finset α} {r : ℕ} (hr : 1 ≤ r) (l : α → ℝ)
    (hz : ∑ i ∈ B, l i = 0) {i : α} (hi : i ∈ B) :
    moment B r (score l) {i} = ((B.card-2).choose (r-1) : ℝ)*l i := by
  have z : ∑ X ∈ B.powersetCard r, score l X = 0 := by rw [score_sum B hr l,hz,mul_zero]
  have miss : (B.powersetCard r).filter (fun X => ¬ ({i} : Finset α) ⊆ X) =
      (B \ {i}).powersetCard r := by
    ext X
    simp only [mem_filter, mem_powersetCard, singleton_subset_iff, subset_sdiff,
      disjoint_singleton_right]
    tauto
  have p := sum_filter_add_sum_filter_not (B.powersetCard r) (fun X => ({i} : Finset α) ⊆ X)
    (score l)
  rw [z,miss,score_sum _ hr,card_sdiff_of_subset (singleton_subset_iff.mpr hi),
    sum_sdiff_eq_sub (singleton_subset_iff.mpr hi),hz,sum_singleton,card_singleton,
    Nat.sub_sub] at p
  rw [moment,← sum_filter]
  change (∑ X ∈ B.powersetCard r with ({i} : Finset α) ⊆ X, score l X) =
      ((B.card-(1+1)).choose (r-1) : ℝ)*l i
  linarith

end Erdos1020.TripleSpectrum

/- # A centered linear score is a first eigenfunction -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem walk_linear {B : Finset α} {r : ℕ} (hr : 1 ≤ r) (l : α → ℝ)
    (hz : ∑ i ∈ B, l i = 0) (s : ℝ) {X : Finset α} (hx : X ∈ B.powersetCard r) :
    walk B r (fun Y => s*score l Y) X = eig B.card r 1 * (s*score l X) := by
  obtain ⟨inc,hc⟩ := mem_powersetCard.mp hx
  rw [walk,neigh_row,← mul_sum,score_sum _ hr l,card_sdiff_of_subset inc,hc,
    sum_sdiff_eq_sub inc,hz]
  simp only [score,eig,pow_one]
  ring

theorem scale_norm {B : Finset α} {r : ℕ} (hr : 1 ≤ r) (l : α → ℝ)
    (hz : ∑ i ∈ B, l i = 0) (s : ℝ) :
    dot B r (fun Y => s*score l Y) (fun Y => s*score l Y) =
      s^2 * (((B.card-2).choose (r-1) : ℝ) * ∑ i ∈ B, l i^2) := by
  have lhs : dot B r (fun Y => s*score l Y) (fun Y => s*score l Y) =
      s^2 * dot B r (score l) (score l) := by
    unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [lhs,score_dot]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [score_single hr l hz hi]; ring

theorem off_linear {B : Finset α} {r : ℕ} {f : Finset α → ℝ} (h : high B r 2 f)
    (l : α → ℝ) (s : ℝ) :
    dot B r (fun Y => s*score l Y) f = 0 := by
  have lhs : dot B r (fun Y => s*score l Y) f = s * dot B r (score l) f := by
    simp only [dot,mul_assoc,mul_sum]
  rw [lhs,score_dot]
  have eq : (∑ i ∈ B, l i * moment B r f {i}) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [h {i} (singleton_subset_iff.mpr hi) (by simp),mul_zero]
  rw [eq,mul_zero]

omit [DecidableEq α] in
theorem coefficient {n r : ℕ} (hr : 1 ≤ r) (hn : n = 3*r+1) :
    ((n-2).choose (r-1) : ℝ) =
      ((n-1).choose (r-1) : ℝ) * ((2*(r:ℝ)+1)/(3*r)) ∧
    ((n-2).choose (r-1) : ℝ) =
      (n.choose r : ℝ) * ((2*(r:ℝ)+1)/(3*n)) := by
  have first := Nat.add_one_mul_choose_eq (n-1) (r-1)
  rw [show n-1+1=n by omega,show r-1+1=r by omega] at first
  have second := Nat.add_one_mul_choose_eq (n-2) (n-r-1)
  rw [show n-2+1=n-1 by omega, show n-r-1+1=n-r by omega,
    show (n-2).choose (n-r-1) = (n-2).choose (r-1) by
      rw [show n-r-1=n-2-(r-1) by omega,Nat.choose_symm (by omega)],
    show (n-1).choose (n-r) = (n-1).choose (r-1) by
      rw [show n-r=n-1-(r-1) by omega,Nat.choose_symm (by omega)],
    show n-r=2*r+1 by omega,show n-1=3*r by omega] at second
  rw [show n-1=3*r by omega] at first ⊢
  have h₁ : (n:ℝ) * ((3*r).choose (r-1) : ℝ) = (n.choose r : ℝ) * r := by
    exact_mod_cast first
  have h₂ : 3*(r:ℝ) * ((n-2).choose (r-1) : ℝ) =
      ((3*r).choose (r-1) : ℝ) * (2*r+1) := by exact_mod_cast second
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  constructor
  · field_simp
    linarith
  · field_simp
    apply mul_left_cancel₀ pr.ne'
    linear_combination (n:ℝ)*h₂ + (2*(r:ℝ)+1)*h₁

end Erdos1020.TripleSpectrum

/- # Recover ordinary degrees from the slot identities -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

variable [Fintype α]

theorem unpermute {r : ℕ} (A : Finset α) (ha : #A = r) (f : Finset α → ℝ)
    (m : α → ℝ)
    (h : ∀ i ∈ A, ∀ w : α → ℝ,
      ∑ π : Equiv.Perm α, w (π i) * (f (A.map π.toEmbedding) - m (π i)) = 0)
    (w : α → ℝ) :
    ∑ X ∈ univ.powersetCard r, ∑ j ∈ X, w j * (f X-m j) = 0 := by
  obtain ⟨c,hc,e⟩ := orbit A ha
  apply mul_left_cancel₀ hc.ne'
  rw [mul_zero,← e (fun X => ∑ j ∈ X, w j * (f X-m j))]
  simp only [sum_map, Equiv.coe_toEmbedding]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => h i hi w

theorem from_degrees {r : ℕ} {μ s d : ℝ} (A : Finset α) (ha : #A = r) (hr : 1 ≤ r)
    (f : Finset α → ℝ) (l : α → ℝ) (z : ∑ i, l i = 0)
    (h : ∀ i ∈ A, ∀ w : α → ℝ, ∑ π : Equiv.Perm α, w (π i) *
      (f (A.map π.toEmbedding)-μ-d*s*l (π i)) = 0) :
    (∑ X ∈ univ.powersetCard r, f X) = (#((univ : Finset α).powersetCard r) : ℝ)*μ ∧
    ∀ i, moment univ r (fun X => f X-μ) {i} =
      (((Fintype.card α)-1).choose (r-1) : ℝ)*(d*s*l i) := by
  let g := fun X => f X-μ
  let m := fun i => d*s*l i
  have sums := unpermute A ha g m h
  constructor
  · have z' : ∑ i, m i = 0 := by rw [show m = (fun i => d*s*l i) from rfl,← mul_sum,z,mul_zero]
    have expand : (∑ X ∈ univ.powersetCard r, ∑ j ∈ X, (1:ℝ)*(g X-m j)) =
        (r:ℝ)*(∑ X ∈ univ.powersetCard r, g X) -
        (∑ X ∈ univ.powersetCard r, score m X) := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun X hx => ?_
      simp only [one_mul,sum_sub_distrib,score,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hx).2]
    have eq := sums (fun _ => 1)
    rw [expand,score_sum univ hr m,z',mul_zero,sub_zero] at eq
    have rp : (0:ℝ) < r := by exact_mod_cast hr
    have zero := (mul_eq_zero.mp eq).resolve_left rp.ne'
    unfold g at zero
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at zero
    exact sub_eq_zero.mp zero
  · intro i
    have eq := sums (fun j => if i=j then 1 else 0)
    have ee : (∑ X ∈ univ.powersetCard r,
        ∑ j ∈ X, (if i=j then 1 else 0)*(g X-m j)) =
        moment univ r g {i} - moment univ r (fun _ => m i) {i} := by
      rw [moment,moment,← sum_sub_distrib]
      refine sum_congr rfl fun X _ => ?_
      simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,singleton_subset_iff]
      split <;> ring
    rw [ee,const_single hr (mem_univ i),card_univ] at eq
    exact sub_eq_zero.mp eq

end Erdos1020.TripleSpectrum

/- # Subtract the constant and linear parts exactly -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem residual {n r : ℕ} (hr : 1 ≤ r) (hn : n = 3*r+1)
    (f : Finset (Fin n) → ℝ) (μ s : ℝ) (l : Fin n → ℝ) (z : ∑ i, l i = 0)
    (mean : (∑ X ∈ univ.powersetCard r, f X) =
      (#((univ : Finset (Fin n)).powersetCard r) : ℝ)*μ)
    (degrees : ∀ i, moment univ r (fun X => f X-μ) {i} =
      ((n-1).choose (r-1) : ℝ)*(((2*(r:ℝ)+1)/(3*r))*s*l i)) :
    high univ r 2 (fun X => f X-μ-s*score l X) := by
  intro T _ hT
  have sub : moment univ r (fun X => f X-μ-s*score l X) T =
      moment univ r (fun X => f X-μ) T - s*moment univ r (score l) T := by
    simpa only [neg_mul,← sub_eq_add_neg] using
      moment_add_mul univ r (-s) (fun X => f X-μ) (score l) T
  rw [sub]
  rcases (show #T=0 ∨ #T=1 by omega) with he|he
  · rw [card_eq_zero.mp he]
    simp only [moment,empty_subset,if_true,centered f mean,score_sum _ hr l,z,mul_zero,sub_zero]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp he
    rw [degrees i,score_single hr l z (mem_univ i),card_univ,Fintype.card_fin,
      (coefficient hr hn).1]
    ring

theorem score_identity {n r : ℕ} (hr : 1 ≤ r) (hn : n = 3*r+1)
    (s : ℝ) (l : Fin n → ℝ) (z : ∑ i, l i = 0)
    (h : (2*(r:ℝ)+1)/(3*n)*(∑ i, l i^2) = 1) :
    dot univ r (fun X => s*score l X) (fun X => s*score l X) =
      (#((univ : Finset (Fin n)).powersetCard r) : ℝ)*s^2 := by
  rw [scale_norm hr l z s,card_powersetCard,card_univ,Fintype.card_fin,
    (coefficient hr hn).2,mul_assoc _ ((2*(r:ℝ)+1)/(3*n)),h,mul_one,mul_comm]

end Erdos1020.TripleSpectrum

/- # A second moment inequality with the exact constant -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem square_mean {B : Finset α} {r : ℕ} (F : Finset (Finset α)) (μ c a : ℝ)
    (h : (∑ X ∈ B.powersetCard r, hit F X) = (#(B.powersetCard r) : ℝ)*μ) :
    ∑ X ∈ B.powersetCard r, (walk B r (hit F) X-c*hit F X)^2 =
      energy B r 1 (-2*c) (c^2-a^2) (hit F) + a^2*((#(B.powersetCard r) : ℝ)*μ) := by
  rw [← h,energy,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  linear_combination a^2 * hit_sq F X

/-- The disjoint average of a flag, after translating by c times that flag.
We know both the constant projection and the first projection exactly. -/
theorem square_bound {r n : ℕ} (hr : 3 ≤ r) (hn : n = 3*r+1)
    (F : Finset (Finset (Fin n))) (μ s : ℝ) (l : Fin n → ℝ)
    (z : ∑ i, l i = 0) (norm : (2*(r:ℝ)+1)/(3*n)*(∑ i, l i^2) = 1)
    (mean : (∑ X ∈ univ.powersetCard r, hit F X) =
      (#((univ : Finset (Fin n)).powersetCard r) : ℝ)*μ)
    (flat : high univ r 2 (fun X => hit F X-μ-s*score l X)) :
    let b := (r:ℝ)/(2*r+1)
    let e := ((r:ℝ)-1)/(4*r+2)
    let g := e*(r-2)/(2*r-1)
    let c := (e-g)/2
    let a := (e+g)/2
    let M := ((1-c)^2-a^2)*μ^2+((b+c)^2-a^2)*s^2+a^2*μ
    ∑ X ∈ univ.powersetCard r, (walk univ r (hit F) X-c*hit F X)^2 ≤
      (#((univ : Finset (Fin n)).powersetCard r) : ℝ)*M := by
  intro b e g c a M
  have hc : #(univ : Finset (Fin n)) = 3*r+1 := by simpa using hn
  have small : 2*r ≤ #(univ : Finset (Fin n)) := by omega
  have h1 : 1 ≤ r := by omega
  have eig1 : eig #(univ : Finset (Fin n)) r 1 = -b := (eig_limits hr hc).1
  let u := fun X => hit F X-μ
  let v := fun X => s*score l X
  have heig : ∀ X ∈ univ.powersetCard r, walk univ r v X = -b*v X := by
    intro X hx
    rw [← eig1]
    exact walk_linear h1 l z s hx
  have ortho : dot univ r v (fun X => u X-v X) = 0 := off_linear flat l s
  have sz : dot univ r v v = (#((univ : Finset (Fin n)).powersetCard r) : ℝ)*s^2 :=
    score_identity h1 hn s l z norm
  have hi : energy univ r 1 (-2*c) (c^2-a^2) (fun X => u X-v X) ≤ 0 := band hr hc _ flat
  rw [square_mean F μ c a mean,mean_split small _ _ _ μ _ mean,
    energy_split _ _ _ _ u v heig ortho,sz]
  dsimp only [M]
  linarith only [hi]

end Erdos1020.TripleSpectrum

/- # Average a scalar minorant over both rows -/

namespace Erdos1020.TripleSpectrum

open Finset

variable {α : Type} [DecidableEq α]

theorem walk_affine {B X : Finset α} {r : ℕ} (hm : 2*r ≤ B.card)
    (hx : X ∈ B.powersetCard r) (f : Finset α → ℝ) (c q w u M : ℝ) :
    walk B r (fun Y => (2*f Y - 2*c*q)*w + u - M) X =
      2*(walk B r f X-c*q)*w + u - M := by
  have e : (fun Y => (2*f Y - 2*c*q)*w + u - M) =
      (fun Y => (u-M-2*c*q*w) + (2*w)*f Y) := by ext; ring
  rw [e,walk_add_mul B r (2*w) (fun _ => u-M-2*c*q*w) f,walk_const hm hx]
  ring

theorem count_pairs {r n : ℕ} (hr : 1 ≤ r) (hn : n = 3*r+1)
    (F : Finset (Finset (Fin n))) (hF : ∀ E ∈ F, #E = r)
    (hm : ¬ F.HasHypergraphMatching 3)
    (l : Fin n → ℝ) (c M : ℝ)
    (sqb : ∑ X ∈ univ.powersetCard r, (walk univ r (hit F) X-c*hit F X)^2 ≤
      (#((univ : Finset (Fin n)).powersetCard r) : ℝ)*M)
    (h p : ℝ → ℝ → ℝ)
    (test : ∀ q ∈ ({0,1} : Set ℝ), ∀ x T : ℝ, 0 ≤ T → T ≤ 1 → q*T ≤ (r:ℝ)/(2*r+1) →
      2*(T-c*q)*h q x+p q x ≤ (T-c*q)^2)
    {A B : Finset (Fin n)} (ha : #A = r) (hb : #B = r) (hd : Disjoint A B) :
    let Φ := fun X Y => (2*hit F Y-2*c*hit F X)*h (hit F X) (score l X)+
      p (hit F X) (score l X) - M
    ∑ π : Equiv.Perm (Fin n), Φ (A.map π.toEmbedding) (B.map π.toEmbedding) ≤ 0 := by
  intro Φ
  have sz : 2*r ≤ #(univ : Finset (Fin n)) := by rw [card_univ,Fintype.card_fin]; omega
  obtain ⟨d,dp,orb⟩ := orbit A ha
  rw [conditional ha hb hd Φ,orb (fun X => walk univ r (Φ X) X)]
  apply mul_nonpos_of_nonneg_of_nonpos dp.le
  calc
    _ ≤ ∑ X ∈ univ.powersetCard r, ((walk univ r (hit F) X-c*hit F X)^2-M) := by
      refine sum_le_sum fun X hx => ?_
      obtain ⟨h0,lo,hi,cap⟩ := bounds hr hn F hF hm hx
      dsimp only [Φ]
      rw [walk_affine sz hx]
      exact sub_le_sub (test _ h0 (score l X) _ lo hi cap) le_rfl
    _ ≤ 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      exact sub_nonpos.mpr sqb

end Erdos1020.TripleSpectrum

/- # The pair-averaging hypothesis of the three-edge reduction -/

open Finset Erdos1020.TripleSpectrum

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro r n hr hn m N μ β d F hF hm f s l z norm cond b e g c a M h p test A B ha hb hd
  have hi : 1 ≤ r := by omega
  have ds : ∀ i ∈ A, ∀ w : Fin n → ℝ, ∑ π : Equiv.Perm (Fin n),
      w (π i) * (hit F (A.map π.toEmbedding) - μ - d*s*l (π i)) = 0 := by
    intro i hA w
    have eq := cond A ha i w
    rw [if_pos hA] at eq
    exact eq
  obtain ⟨mean,deg⟩ := from_degrees A ha hi (hit F) l z ds
  rw [Fintype.card_fin] at deg
  have flat := residual hi hn (hit F) μ s l z mean deg
  have sqb := square_bound hr hn F μ s l z norm mean flat
  have fin := count_pairs hi hn F hF hm l c M sqb h p test ha hb hd
  dsimp only [score] at fin
  simp only [sum_map,Equiv.coe_toEmbedding] at fin
  exact fin
