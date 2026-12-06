import OMAReductions.R_oeis_a358337_R1

/-!
# An injective integer labeling of the square grid by neighbor sums

Two initial rows determine all other rows by the four-neighbor equation. The
coefficients of a site on either side of those rows reach both edges of a
finite interval. For a pair of distinct sites, an edge coefficient or the
very next coefficient separates the two forms. This confines to a finite box
all pairs whose last differing input has a prescribed index. We choose the
integer row entries successively to separate these finite sets of pairs,
then use the bijection from spiral indices to grid cells.
-/

namespace A358337Grid

/-- Row 0 represents time -1. Row 1 is the point mass at time 0. -/
def kernelAux : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, j => if j = 0 then 1 else 0
  | r+2, j => kernelAux (r+1) j - kernelAux (r+1) (j-1) -
      kernelAux (r+1) (j+1) - kernelAux r j

def kernel (r : ℕ) : ℤ → ℤ := kernelAux (r+1)

theorem kernel_zero (j : ℤ) : kernel 0 j = (if j = 0 then 1 else 0) := rfl

theorem kernel_one (j : ℤ) : kernel 1 j =
    kernel 0 j - kernel 0 (j-1) - kernel 0 (j+1) := by
  change _ - 0 = _
  rw [sub_zero]
  rfl

theorem kernel_recurrence (r : ℕ) (j : ℤ) : kernel (r+2) j =
    kernel (r+1) j - kernel (r+1) (j-1) - kernel (r+1) (j+1) - kernel r j := rfl

theorem kernelAux_even (r : ℕ) (j : ℤ) : kernelAux r (-j) = kernelAux r j := by
  induction r using Nat.twoStepInduction generalizing j with
  | zero => rfl
  | one => simp [kernelAux]
  | more r ih0 ih1 =>
    simp only [kernelAux, show -j-1 = -(j+1) by ring, show -j+1 = -(j-1) by ring,
      ih0, ih1]
    ring

theorem kernel_even (r : ℕ) (j : ℤ) : kernel r (-j) = kernel r j := kernelAux_even _ _

theorem kernelAux_zero_right (r : ℕ) (j : ℤ) (hj : (r : ℤ) ≤ j) : kernelAux r j = 0 := by
  induction r using Nat.twoStepInduction generalizing j with
  | zero => rfl
  | one =>
    have hn : j ≠ 0 := by omega
    simp [kernelAux, hn]
  | more r ih0 ih1 =>
    rw [kernelAux, ih1 j (by omega), ih1 (j-1) (by omega),
      ih1 (j+1) (by omega), ih0 j (by omega)]
    norm_num

theorem kernel_outside (r : ℕ) (j : ℤ) (hj : (r : ℤ) < |j|) : kernel r j = 0 := by
  rcases lt_abs.mp hj with h|h
  · exact kernelAux_zero_right _ _ (by omega)
  · rw [←kernel_even r j]
    exact kernelAux_zero_right _ _ (by omega)

theorem kernel_right_edge (r : ℕ) : kernel r (r : ℤ) = (-1 : ℤ)^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    change kernelAux (r+2) ((r:ℤ)+1) = _
    rw [kernelAux, kernelAux_zero_right (r+1) ((r:ℤ)+1) (by omega),
      kernelAux_zero_right (r+1) ((r:ℤ)+1+1) (by omega),
      kernelAux_zero_right r ((r:ℤ)+1) (by omega), add_sub_cancel_right]
    change 0 - kernel r (r:ℤ) - 0 - 0 = _
    rw [ih, pow_succ]
    ring

theorem kernel_left_edge (r : ℕ) : kernel r (-(r : ℤ)) = (-1 : ℤ)^r :=
  (kernel_even _ _).trans (kernel_right_edge _)

theorem kernel_right_neighbor (r : ℕ) :
    kernel (r+1) (r : ℤ) = ((r:ℤ)+1)*(-1:ℤ)^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [kernel_recurrence]
    push_cast
    rw [show (r:ℤ)+1-1 = r by ring, ih, ← Nat.cast_succ, kernel_right_edge,
      kernel_outside (r+1) ((r+1:ℕ)+1) (by rw [abs_of_nonneg (by positivity)]; omega),
      kernel_outside r (r+1 : ℕ) (by rw [abs_of_nonneg (by positivity)]; omega)]
    push_cast
    rw [pow_succ]
    ring

theorem kernel_left_neighbor (r : ℕ) :
    kernel (r+1) (-(r:ℤ)) = ((r:ℤ)+1)*(-1:ℤ)^r :=
  (kernel_even _ _).trans (kernel_right_neighbor _)

end A358337Grid

namespace A358337Grid

def translatedCoeff (upper : Bool) (r : ℕ) (x : ℤ) (row : Bool) (j : ℤ) : ℤ :=
  if upper = row then kernel r (j - x) else -kernelAux r (j - x)

theorem translatedCoeff_reflect (upper : Bool) (r : ℕ) (x : ℤ) (row : Bool) (j : ℤ) :
    translatedCoeff upper r x row (-j) = translatedCoeff upper r (-x) row j := by
  unfold translatedCoeff
  rw [show -j-x = -(j- -x) by ring, kernel_even, kernelAux_even]

theorem kernel_inward_abs (r : ℕ) : |kernel r ((r:ℤ)-1)| = (r:ℤ) := by
  cases r with
  | zero => decide
  | succ r =>
    rw [Nat.cast_succ, add_sub_cancel_right, kernel_right_neighbor, abs_mul, abs_pow]
    simp [abs_of_nonneg (show 0 ≤ (r:ℤ)+1 by omega)]

private theorem right_separation {u v : Bool} {r s : ℕ} {x y : ℤ}
    (hd : u ≠ v ∨ r ≠ s ∨ x ≠ y) (h : y+(s:ℤ) ≤ x+(r:ℤ)) :
    ∃ j : ℤ, x+(r:ℤ) ≤ |j|+1 ∧
      translatedCoeff u r x u j ≠ translatedCoeff v s y u j := by
  let e := x+(r:ℤ)
  have hloc : e-x=(r:ℤ) := by dsimp [e]; ring
  have hedge : translatedCoeff u r x u e = (-1:ℤ)^r := by
    simp [translatedCoeff, hloc, kernel_right_edge]
  have hpos : e ≤ |e|+1 := by have := le_abs_self e; omega
  rcases lt_or_eq_of_le h with hlt|heq
  · refine ⟨e, hpos, ?_⟩
    have hout : (s:ℤ) < e-y := by dsimp [e]; omega
    have hzero : translatedCoeff v s y u e = 0 := by
      unfold translatedCoeff
      rw [kernel_outside _ _ (lt_abs.mpr (Or.inl hout)),
        kernelAux_zero_right _ _ hout.le]
      simp
    rw [hedge,hzero]
    exact pow_ne_zero _ (by decide)
  · have hy : e-y=(s:ℤ) := by dsimp [e]; omega
    by_cases hv : v = u
    · have hrs : r ≠ s := by
        intro hrs
        have hxy : x = y := by omega
        exact hd.elim (fun hne => hne hv.symm)
          (fun alt => alt.elim (fun hne => hne hrs) (fun hne => hne hxy))
      refine ⟨e-1, by have := le_abs_self (e-1); dsimp [e] at *; omega, ?_⟩
      intro he
      have ha := congrArg abs he
      simp [translatedCoeff, hv] at ha
      rw [show e-1-x=(r:ℤ)-1 by omega, show e-1-y=(s:ℤ)-1 by omega,
        kernel_inward_abs,kernel_inward_abs] at ha
      omega
    · refine ⟨e, hpos, ?_⟩
      rw [hedge]
      simp only [translatedCoeff,hv,if_false,hy,kernelAux_zero_right s (s:ℤ) le_rfl,neg_zero]
      exact pow_ne_zero _ (by decide)

private theorem ordered_separation {u v : Bool} {r s : ℕ} {x y : ℤ}
    (hd : u ≠ v ∨ r ≠ s ∨ x ≠ y) (h : |y|+(s:ℤ) ≤ |x|+(r:ℤ)) :
    ∃ row j, |x|+(r:ℤ) ≤ |j|+1 ∧
      translatedCoeff u r x row j ≠ translatedCoeff v s y row j := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h ⊢
    obtain ⟨j,hj,hneq⟩ := right_separation hd (by have := le_abs_self y; omega)
    exact ⟨u,j,hj,hneq⟩
  · rw [abs_of_nonpos (by omega : x ≤ 0)] at h ⊢
    have hd' : u ≠ v ∨ r ≠ s ∨ -x ≠ -y := by simpa using hd
    obtain ⟨j,hj,hneq⟩ := right_separation hd'
      (by have := neg_le_abs y; omega)
    refine ⟨u,-j,by simpa using hj, ?_⟩
    simpa only [translatedCoeff_reflect] using hneq

theorem translated_separated {upper₁ upper₂ : Bool} {r₁ r₂ : ℕ} {x₁ x₂ : ℤ}
    (h : upper₁ ≠ upper₂ ∨ r₁ ≠ r₂ ∨ x₁ ≠ x₂) :
    ∃ (row : Bool) (j : ℤ), max (|x₁|+(r₁:ℤ)) (|x₂|+(r₂:ℤ)) ≤ |j|+1 ∧
      translatedCoeff upper₁ r₁ x₁ row j ≠ translatedCoeff upper₂ r₂ x₂ row j := by
  rcases le_total (|x₂|+(r₂:ℤ)) (|x₁|+(r₁:ℤ)) with hle|hle
  · rw [max_eq_left hle]
    exact ordered_separation h hle
  · rw [max_eq_right hle]
    have h' : upper₂ ≠ upper₁ ∨ r₂ ≠ r₁ ∨ x₂ ≠ x₁ := by
      rcases h with a|a|a
      · exact Or.inl a.symm
      · exact Or.inr (Or.inl a.symm)
      · exact Or.inr (Or.inr a.symm)
    obtain ⟨row,j,hj,hneq⟩ := ordered_separation h' hle
    exact ⟨row,j,hj,hneq.symm⟩

end A358337Grid

namespace A358337Grid

private noncomputable def dominantWeight {ι : Type*} (bad : ℕ → Finset ι) (coef : ι → ℕ → ℤ) (n : ℕ) : ℤ :=
  1 + ∑ i ∈ bad n, |∑ j : Fin n, coef i j * dominantWeight bad coef j|
termination_by n
decreasing_by exact j.isLt

/-- Choose a single integer sequence that separates finitely many new linear forms at
    each position, whenever their coefficient at that position is nonzero. -/
theorem separating_weights {ι : Type*} (bad : ℕ → Finset ι) (coef : ι → ℕ → ℤ) :
    ∃ w : ℕ → ℤ, ∀ n i, i ∈ bad n → coef i n ≠ 0 →
      ∑ j ∈ Finset.range (n+1), coef i j * w j ≠ 0 := by
  classical
  let w := dominantWeight bad coef
  refine ⟨w, ?_⟩
  intro n i hi hn hz
  let s : ℤ := ∑ j ∈ Finset.range n, coef i j * w j
  have he : w n = 1 + ∑ b ∈ bad n, |∑ j : Fin n, coef b j * w j| := by change dominantWeight bad coef n = _; rw [dominantWeight]
  have hsum : |s| < w n := by
    rw [he]
    have h := Finset.single_le_sum (s := bad n)
      (f := fun b => |∑ j : Fin n, coef b j * w j|) (fun b _ => abs_nonneg _) hi
    have hcast : (∑ j : Fin n, coef i j * w j) = s := Fin.sum_univ_eq_sum_range (fun j => coef i j * w j) n
    rw [hcast] at h
    omega
  rw [Finset.sum_range_succ] at hz
  change s + coef i n * w n = 0 at hz
  have hw : 0 < w n := lt_of_le_of_lt (abs_nonneg _) hsum
  rcases lt_or_gt_of_ne hn with h | h
  · have hm : coef i n * w n ≤ -1 * w n := mul_le_mul_of_nonneg_right (by omega) hw.le
    have := le_abs_self s
    omega
  · have hm : 1 * w n ≤ coef i n * w n := mul_le_mul_of_nonneg_right (by omega) hw.le
    have := neg_abs_le s
    omega

end A358337Grid

namespace A358337Grid

theorem translated_finite (u : Bool) (r : ℕ) (x : ℤ) :
    Function.HasFiniteSupport (fun c : Bool × ℤ => translatedCoeff u r x c.1 c.2) := by
  have hbox := (Set.finite_univ (α := Bool)).prod (Set.finite_Icc (x-(r:ℤ)) (x+(r:ℤ)))
  apply hbox.subset
  rintro ⟨row,j⟩ h
  refine ⟨Set.mem_univ _, ?_⟩
  change translatedCoeff u r x row j ≠ 0 at h
  change x - (r:ℤ) ≤ j ∧ j ≤ x + (r:ℤ)
  by_contra! hn
  have hout : (r:ℤ) < |j-x| := by rw [lt_abs]; omega
  have hz : kernelAux r (j-x) = 0 := by
    cases r with
    | zero => rfl
    | succ s =>
      change kernel s (j-x) = 0
      exact kernel_outside _ _ (by omega)
  simp [translatedCoeff, hz, kernel_outside r (j-x) hout] at h

theorem finsum_bool_rows (f : Bool × ℤ → ℤ) (hf : Function.HasFiniteSupport f) :
    (∑ᶠ c, f c) = (∑ᶠ j : ℤ, f (true,j)) + ∑ᶠ j : ℤ, f (false,j) := by
  classical
  let J := (hf.image Prod.snd).toFinset
  have hJ {b : Bool} {j : ℤ} (h : f (b,j) ≠ 0) : j ∈ J :=
    ((hf.image Prod.snd).mem_toFinset).mpr ⟨(b,j), h, rfl⟩
  have hrow (b : Bool) : (∑ᶠ j : ℤ, f (b,j)) = ∑ j ∈ J, f (b,j) :=
    finsum_eq_sum_of_support_subset _ (fun _ h => hJ h)
  rw [hrow true, hrow false, finsum_eq_sum_of_support_subset f (s := Finset.univ ×ˢ J),
    Finset.sum_product, Fintype.sum_bool]
  rintro ⟨b,j⟩ h
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hJ h⟩

private abbrev Seed := Bool × ℤ
private abbrev Site := Bool × ℕ × ℤ

private def coefficient (p : Site) (c : Seed) : ℤ :=
  translatedCoeff p.1 p.2.1 p.2.2 c.1 c.2

private noncomputable def siteBox (B : ℕ) : Finset Site :=
  Finset.univ ×ˢ (Finset.range (B+1) ×ˢ Finset.Icc (-(B:ℤ)) (B:ℤ))

private theorem mem_siteBox (p : Site) {B : ℕ} (h : |p.2.2| + (p.2.1:ℤ) ≤ (B:ℤ)) :
    p ∈ siteBox B := by
  obtain ⟨u,r,x⟩ := p
  change |x| + (r:ℤ) ≤ B at h
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ?_⟩⟩
  · change r < B+1
    have := abs_nonneg x; omega
  · change -(B:ℤ) ≤ x ∧ x ≤ B
    have := le_abs_self x; have := neg_le_abs x; omega

theorem exists_separating_seed :
    ∃ w : Bool → ℤ → ℤ, Function.Injective (fun p : Bool × ℕ × ℤ =>
      ∑ᶠ c : Bool × ℤ, translatedCoeff p.1 p.2.1 p.2.2 c.1 c.2 * w c.1 c.2) := by
  classical
  let e : ℕ ≃ Seed := Classical.choice nonempty_equiv_of_countable
  let bound (n : ℕ) := (∑ j ∈ Finset.range (n+1), (e j).2.natAbs) + 1
  let bad (n : ℕ) := siteBox (bound n) ×ˢ siteBox (bound n)
  let dif (pq : Site × Site) (j : ℕ) := coefficient pq.1 (e j) - coefficient pq.2 (e j)
  obtain ⟨w, hw⟩ := separating_weights bad dif
  let W (c : Seed) := w (e.symm c)
  refine ⟨fun b j => W (b,j), ?_⟩
  intro p q heq
  by_contra hpq
  have hparts : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 ∨ p.2.2 ≠ q.2.2 := by
    by_contra! h
    exact hpq (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  obtain ⟨row, j, hloc, hdiff⟩ := translated_separated hparts
  let t := e.symm (row,j)
  have hcoef : dif (p,q) t ≠ 0 := by
    simpa [dif, coefficient, t, sub_ne_zero] using hdiff
  have hf (s : Site) : Function.HasFiniteSupport (coefficient s ∘ e) :=
    Function.HasFiniteSupport.comp_of_injective e.injective
      (translated_finite s.1 s.2.1 s.2.2)
  have hdf : Function.HasFiniteSupport (dif (p,q)) := (hf p).sub (hf q)
  let supp := hdf.toFinset
  have hmem (a : ℕ) : a ∈ supp ↔ dif (p,q) a ≠ 0 := hdf.mem_toFinset
  have ht : t ∈ supp := (hmem t).mpr hcoef
  let n := supp.max' ⟨t, ht⟩
  have hn : n ∈ supp := Finset.max'_mem _ _
  have htn : t ≤ n := Finset.le_max' _ _ ht
  have hjbound : |j|+1 ≤ (bound n : ℤ) := by
    have h := Finset.single_le_sum (s := Finset.range (n+1))
      (f := fun i => (e i).2.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : t<n+1))
    have hvalue : (e t).2 = j := by simp [t]
    rw [hvalue] at h
    have h' : j.natAbs + 1 ≤ bound n := by dsimp [bound]; omega
    rw [← Int.natCast_natAbs]
    exact_mod_cast h'
  have hpbad : (p,q) ∈ bad n := Finset.mem_product.mpr
    ⟨mem_siteBox p ((le_max_left _ _).trans <| hloc.trans hjbound),
     mem_siteBox q ((le_max_right _ _).trans <| hloc.trans hjbound)⟩
  have hnot := hw n (p,q) hpbad ((hmem n).mp hn)
  apply hnot
  have htrunc : (∑ᶠ i : ℕ, dif (p,q) i * w i) =
      ∑ i ∈ Finset.range (n+1), dif (p,q) i * w i := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    have hz : dif (p,q) i ≠ 0 := fun h => hi (by simp [h])
    exact Finset.mem_range.mpr (by have := Finset.le_max' _ _ ((hmem i).mpr hz); omega)
  rw [← htrunc]
  let g (s : Site) (c : Seed) := coefficient s c * W c
  have hg (s : Site) : Function.HasFiniteSupport (g s) :=
    (translated_finite s.1 s.2.1 s.2.2).mul_left W
  change (∑ᶠ c, g p c) = ∑ᶠ c, g q c at heq
  calc
    (∑ᶠ i, dif (p,q) i * w i) = ∑ᶠ i : ℕ, (g p (e i) - g q (e i)) := by
      apply finsum_congr
      intro i
      simp [dif, g, W, sub_mul]
    _ = ∑ᶠ c : Seed, (g p c - g q c) := finsum_comp_equiv e (f := fun c => g p c - g q c)
    _ = 0 := by rw [finsum_sub_distrib (hg p) (hg q), heq, sub_self]

end A358337Grid

namespace A358337Grid
noncomputable section

def rowConv (r : ℕ) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  ∑ᶠ j : ℤ, kernelAux r (j-x) * f j

theorem summand_support (r : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    Function.HasFiniteSupport (fun j : ℤ => kernelAux r (j-x) * f j) := by
  apply (Set.finite_Icc (x-(r:ℤ)) (x+r)).subset
  intro j hj
  rw [Function.mem_support] at hj
  by_contra outside
  have h : (r : ℤ) < |j-x| := by
    simp only [Set.mem_Icc,not_and_or,not_le] at outside
    rcases outside with h|h
    · apply lt_abs.mpr; right; omega
    · apply lt_abs.mpr; left; omega
  cases r with
  | zero => simp [kernelAux] at hj
  | succ r =>
    change kernel r (j-x)*f j ≠ 0 at hj
    rw [kernel_outside r _ (by omega),zero_mul] at hj
    exact hj rfl

@[simp] theorem rowConv_zero (f : ℤ → ℤ) (x : ℤ) : rowConv 0 f x = 0 := by
  simp [rowConv,kernelAux]

@[simp] theorem rowConv_one (f : ℤ → ℤ) (x : ℤ) : rowConv 1 f x = f x := by
  unfold rowConv
  rw [finsum_eq_single _ x]
  · simp [kernelAux]
  · intro j hj
    simp [kernelAux, sub_ne_zero.mpr hj]

theorem rowConv_recurrence (r : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    rowConv (r+2) f x = rowConv (r+1) f x - rowConv (r+1) f (x+1) -
      rowConv (r+1) f (x-1) - rowConv r f x := by
  unfold rowConv
  let term := fun (a : ℕ) (b j : ℤ) => kernelAux a (j-b) * f j
  let A := term (r+1) x
  let B := term (r+1) (x+1)
  let C := term (r+1) (x-1)
  let D := term r x
  have ha : Function.HasFiniteSupport A := summand_support _ _ _
  have hb : Function.HasFiniteSupport B := summand_support _ _ _
  have hc : Function.HasFiniteSupport C := summand_support _ _ _
  have hd : Function.HasFiniteSupport D := summand_support _ _ _
  calc
    _ = ∑ᶠ j : ℤ, (A j - B j - C j - D j) := by
      apply finsum_congr
      intro j
      dsimp [A,B,C,D,term]
      rw [kernelAux]
      rw [show j-(x+1) = j-x-1 by ring, show j-(x-1) = j-x+1 by ring]
      ring
    _ = _ := by
      have first := finsum_sub_distrib ((ha.sub hb).sub hc) hd
      have second := finsum_sub_distrib (ha.sub hb) hc
      have third := finsum_sub_distrib ha hb
      simp only [Pi.sub_apply] at first second third
      change _ = finsum A - finsum B - finsum C - finsum D
      linear_combination first + second + third

def halfGrid (A B : ℤ → ℤ) (r : ℕ) (x : ℤ) : ℤ :=
  rowConv (r+1) B x - rowConv r A x

@[simp] theorem halfGrid_zero (A B : ℤ → ℤ) (x : ℤ) : halfGrid A B 0 x = B x := by
  simp [halfGrid]
theorem halfGrid_one (A B : ℤ → ℤ) (x : ℤ) :
    halfGrid A B 1 x = B x - B (x+1) - B (x-1) - A x := by
  unfold halfGrid
  rw [rowConv_recurrence 0]
  simp

theorem halfGrid_recurrence (A B : ℤ → ℤ) (r : ℕ) (x : ℤ) :
    halfGrid A B (r+2) x = halfGrid A B (r+1) x - halfGrid A B (r+1) (x+1)
      - halfGrid A B (r+1) (x-1) - halfGrid A B r x := by
  unfold halfGrid
  linear_combination rowConv_recurrence (r+1) B x - rowConv_recurrence r A x

def grid (A B : ℤ → ℤ) (x : ℤ) : ℤ → ℤ
  | .ofNat 0 => A x
  | .ofNat (r+1) => halfGrid A B r x
  | .negSucc r => halfGrid B A (r+1) x

theorem grid_upper (A B : ℤ → ℤ) (x : ℤ) (r : ℕ) :
    grid A B x (1+(r:ℤ)) = halfGrid A B r x := by
  rw [add_comm]
  rfl

theorem grid_lower (A B : ℤ → ℤ) (x : ℤ) (r : ℕ) :
    grid A B x (-(r:ℤ)) = halfGrid B A r x := by
  cases r with
  | zero => simp [grid]
  | succ r => rfl

theorem grid_adjacency (A B : ℤ → ℤ) (x y : ℤ) :
    grid A B x y = grid A B (x+1) y + grid A B (x-1) y +
      grid A B x (y+1) + grid A B x (y-1) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero =>
      change A x = A (x+1) + A (x-1) + halfGrid A B 0 x + halfGrid B A 1 x
      rw [halfGrid_zero,halfGrid_one]
      ring
    | succ n =>
      cases n with
      | zero =>
        change halfGrid A B 0 x = halfGrid A B 0 (x+1) + halfGrid A B 0 (x-1) +
          halfGrid A B 1 x + A x
        simp only [halfGrid_zero,halfGrid_one]; ring
      | succ n =>
        rw [show Int.ofNat (n+1+1) - 1 = Int.ofNat (n+1) by change ((↑(n+1+1 : ℕ) : ℤ) - 1) = ↑(n+1 : ℕ); push_cast; ring]
        change halfGrid A B (n+1) x = halfGrid A B (n+1) (x+1) + halfGrid A B (n+1) (x-1) +
          halfGrid A B (n+2) x + halfGrid A B n x
        linear_combination -(halfGrid_recurrence A B n x)
  | negSucc n =>
    have recur := halfGrid_recurrence B A n x
    cases n with
    | zero =>
      change halfGrid B A 1 x = halfGrid B A 1 (x+1) + halfGrid B A 1 (x-1) +
        A x + halfGrid B A 2 x
      rw [halfGrid_zero] at recur
      linear_combination -recur
    | succ n =>
      change halfGrid B A (n+2) x = halfGrid B A (n+2) (x+1) + halfGrid B A (n+2) (x-1) +
        halfGrid B A (n+1) x + halfGrid B A (n+3) x
      linear_combination -recur

end
end A358337Grid

namespace A358337Grid
noncomputable section
section Bridge

variable (rowSum : ∀ (f : Bool × ℤ → ℤ), Function.HasFiniteSupport f →
    (∑ᶠ c, f c) = (∑ᶠ j : ℤ, f (true,j)) + ∑ᶠ j : ℤ, f (false,j))
variable (coeffFinite : ∀ (u : Bool) (r : ℕ) (x : ℤ),
    Function.HasFiniteSupport (fun c : Bool × ℤ => translatedCoeff u r x c.1 c.2))

include rowSum coeffFinite in
theorem halfGrid_as_evaluation (w : Bool → ℤ → ℤ) (u : Bool) (r : ℕ) (x : ℤ) :
    (∑ᶠ c : Bool × ℤ, translatedCoeff u r x c.1 c.2 * w c.1 c.2) =
      (if u then halfGrid (w false) (w true) r x else halfGrid (w true) (w false) r x) := by
  have hf : Function.HasFiniteSupport
      (fun c : Bool × ℤ => translatedCoeff u r x c.1 c.2 * w c.1 c.2) :=
    (coeffFinite u r x).mul_left (fun c => w c.1 c.2)
  rw [rowSum _ hf]
  cases u <;> simp [translatedCoeff,halfGrid,rowConv,kernel,neg_mul,finsum_neg_distrib] <;> ring

def siteCode (p : ℤ × ℤ) : Bool × ℕ × ℤ :=
  match p.2 with
  | .ofNat 0 => (false,0,p.1)
  | .ofNat (r+1) => (true,r,p.1)
  | .negSucc r => (false,r+1,p.1)

def siteDecode (s : Bool × ℕ × ℤ) : ℤ × ℤ :=
  (s.2.2, if s.1 then 1+(s.2.1:ℤ) else -(s.2.1:ℤ))

theorem siteCode_injective : Function.Injective siteCode := by
  apply Function.LeftInverse.injective (g:=siteDecode)
  rintro ⟨x, y⟩
  cases y with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ r =>
      change (x,1+(r:ℤ)) = (x, (↑(r+1 : ℕ) : ℤ))
      simp [add_comm]
  | negSucc r => rfl

include rowSum coeffFinite in
theorem grid_as_evaluation (w : Bool → ℤ → ℤ) (p : ℤ × ℤ) :
    grid (w false) (w true) p.1 p.2 =
      ∑ᶠ c : Bool × ℤ, translatedCoeff (siteCode p).1 (siteCode p).2.1
        (siteCode p).2.2 c.1 c.2 * w c.1 c.2 := by
  rw [halfGrid_as_evaluation rowSum coeffFinite]
  rcases p with ⟨x,y⟩
  cases y with
  | ofNat n =>
    cases n with
    | zero => simp only [siteCode,grid,Bool.false_eq_true,if_false,halfGrid_zero]
    | succ r => rfl
  | negSucc r => rfl

include rowSum coeffFinite in
theorem grid_injective_of_separating (w : Bool → ℤ → ℤ)
    (hw : Function.Injective (fun p : Bool × ℕ × ℤ => ∑ᶠ c : Bool × ℤ,
      translatedCoeff p.1 p.2.1 p.2.2 c.1 c.2 * w c.1 c.2)) :
    Function.Injective (fun p : ℤ × ℤ => grid (w false) (w true) p.1 p.2) := by
  intro p q h
  change grid (w false) (w true) p.1 p.2 = grid (w false) (w true) q.1 q.2 at h
  rw [grid_as_evaluation rowSum coeffFinite w p, grid_as_evaluation rowSum coeffFinite w q] at h
  exact siteCode_injective (hw h)

end Bridge
end
end A358337Grid

namespace SpiralGrid

open OMA.S_oeis_a358337

private def shellStart (r : ℕ) : ℕ := (2*r - 1)^2

private lemma shell_width {r : ℕ} (hr : 0 < r) :
    shellStart r + 8*r = (2*r+1)^2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  unfold shellStart
  rw [show 2 * (t+1) - 1 = 2*t+1 by omega]
  simp only [Nat.succ_eq_add_one]
  ring

private lemma shell_for_index {n : ℕ} (hn : 0 < n) :
    ∃ r k : ℕ, 0 < r ∧ k < 8*r ∧ n = shellStart r + k := by
  let r := spiralRadius n
  have hs := Nat.sqrt_pos.mpr hn
  have hr : 0 < r := by dsimp [r, spiralRadius]; omega
  have hlo : shellStart r ≤ n := by
    apply Nat.le_sqrt'.mp
    dsimp [r, spiralRadius]
    omega
  have hhi : n < (2*r+1)^2 := by
    apply Nat.sqrt_lt'.mp
    dsimp [r, spiralRadius]
    omega
  rw [← shell_width hr] at hhi
  exact ⟨r, n - shellStart r, hr, by omega, by omega⟩

private def sidePoint (r k : ℤ) : ℤ × ℤ :=
  if k < 2*r then (r, 1-r+k)
  else if k < 4*r then (3*r-1-k, r)
  else if k < 6*r then (-r, 5*r-1-k)
  else (1-7*r+k, -r)

private lemma cell_from_offset {r k : ℕ} (hr : 0 < r) (hk : k < 8*r) :
    spiralCell (shellStart r+k) = sidePoint r k := by
  let n := shellStart r+k
  have hlo : 2*r-1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by dsimp [n, shellStart]; omega)
  have hhi : Nat.sqrt n < 2*r+1 := Nat.sqrt_lt'.mpr (by dsimp [n]; rw [← shell_width hr]; omega)
  have hradius : spiralRadius n = r := by unfold spiralRadius; omega
  have hn : n ≠ 0 := by
    have h : 0 < (2*r-1)^2 := Nat.pow_pos (by omega)
    dsimp [n, shellStart]
    omega
  change spiralCell n = _
  have hdiff : n - (2*r-1)^2 = k := by dsimp [n, shellStart]; omega
  simp only [spiralCell, if_neg hn, hradius, hdiff, sidePoint]
  split_ifs <;> first | rfl | omega

private def ringRadius (z : ℤ × ℤ) : ℤ := max |z.1| |z.2|

private def ringOffset (r : ℤ) (z : ℤ × ℤ) : ℤ :=
  if z.1 = r ∧ -r < z.2 then z.2+r-1
  else if z.2 = r then 3*r-1-z.1
  else if z.1 = -r then 5*r-1-z.2
  else z.1+7*r-1

private lemma side_encodes {r k : ℤ} (hr : 0 < r) (hk0 : 0 ≤ k) (hk : k < 8*r) :
    ringRadius (sidePoint r k) = r ∧ ringOffset r (sidePoint r k) = k := by
  unfold sidePoint
  split_ifs <;> simp only [ringRadius, ringOffset, abs, max_def] <;>
    split_ifs <;> (try simp only [true_and] at *) <;> omega

private lemma decode_side {z : ℤ × ℤ} (hz : z ≠ (0,0)) :
    0 < ringRadius z ∧ 0 ≤ ringOffset (ringRadius z) z ∧
    ringOffset (ringRadius z) z < 8*ringRadius z ∧
    sidePoint (ringRadius z) (ringOffset (ringRadius z) z) = z := by
  obtain ⟨x,y⟩ := z
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! he
    exact hz (by simp [he.1, he.2])
  let r := ringRadius (x,y)
  have bounds : 0 < r ∧ -r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r ∧
      (x = r ∨ x = -r ∨ y = r ∨ y = -r) := by
    dsimp only [r, ringRadius]
    simp only [abs, max_def]
    split_ifs <;> omega
  change 0 < r ∧ 0 ≤ ringOffset r (x,y) ∧ ringOffset r (x,y) < 8*r ∧
    sidePoint r (ringOffset r (x,y)) = (x,y)
  unfold ringOffset
  split_ifs <;> simp only [sidePoint] <;> split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- The explicit square spiral enumerates every lattice point exactly once. -/
theorem spiral_bijective : Function.Bijective spiralCell := by
  have origin : spiralCell 0 = (0,0) := by simp [spiralCell]
  have nonzero {r k : ℕ} (hr : 0 < r) (hk : k < 8*r) :
      sidePoint (r : ℤ) k ≠ (0,0) := by
    obtain ⟨h,_⟩ := side_encodes (r := (r : ℤ)) (k := (k : ℤ))
      (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hk)
    intro he
    rw [he] at h
    simp [ringRadius] at h
    omega
  constructor
  · intro i j he
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · by_contra h
      obtain ⟨r,k,hr,hk,rfl⟩ := shell_for_index (n := j) (by omega)
      rw [origin, cell_from_offset hr hk] at he
      exact nonzero hr hk he.symm
    obtain ⟨r,k,hr,hk,rfl⟩ := shell_for_index hi
    rw [cell_from_offset hr hk] at he
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [origin] at he
      exact (nonzero hr hk he).elim
    obtain ⟨s,l,hs,hl,rfl⟩ := shell_for_index hj
    rw [cell_from_offset hs hl] at he
    obtain ⟨h₁,h₂⟩ := side_encodes (r := (r : ℤ)) (k := (k : ℤ))
      (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hk)
    obtain ⟨h₃,h₄⟩ := side_encodes (r := (s : ℤ)) (k := (l : ℤ))
      (by exact_mod_cast hs) (by positivity) (by exact_mod_cast hl)
    have hrs : r = s := by rw [he, h₃] at h₁; omega
    subst s
    rw [he, h₄] at h₂
    omega
  · intro z
    by_cases hz : z = (0,0)
    · exact ⟨0, origin.trans hz.symm⟩
    obtain ⟨hr,hk0,hk,hz'⟩ := decode_side hz
    let r := (ringRadius z).toNat
    let k := (ringOffset (ringRadius z) z).toNat
    have hr' : (r : ℤ) = ringRadius z := Int.toNat_of_nonneg hr.le
    have hk' : (k : ℤ) = ringOffset (ringRadius z) z := Int.toNat_of_nonneg hk0
    refine ⟨shellStart r + k, ?_⟩
    rw [cell_from_offset (r := r) (k := k) (by omega) (by omega), hr', hk', hz']

private def fourCells (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x+1,y), (x-1,y), (x,y+1), (x,y-1)}

private lemma mem_fourCells (p : ℤ × ℤ) (x y : ℤ) :
    p ∈ fourCells x y ↔ Adjacent p (x,y) := by
  obtain ⟨u,v⟩ := p
  simp only [fourCells, Adjacent, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, abs, max_def]
  split_ifs <;> omega

private lemma sum_fourCells (F : ℤ × ℤ → ℤ) (x y : ℤ) :
    (fourCells x y).sum F = F (x+1,y) + F (x-1,y) + F (x,y+1) + F (x,y-1) := by
  unfold fourCells
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.sum_singleton]
  abel

/-- Transport an injective four-neighbor eigenfunction to the sequence indexed by the spiral. -/
theorem sumSpiral_of_grid (F : ℤ × ℤ → ℤ) (hF : Function.Injective F)
    (rule : ∀ x y : ℤ, F (x,y) = F (x+1,y) + F (x-1,y) + F (x,y+1) + F (x,y-1)) :
    IsSumSpiral (fun n => F (spiralCell n)) := by
  classical
  let e : ℕ ≃ ℤ × ℤ := Equiv.ofBijective spiralCell spiral_bijective
  refine ⟨hF.comp spiral_bijective.1, ?_⟩
  intro n
  obtain ⟨x,y,hxy⟩ : ∃ x y : ℤ, spiralCell n = (x,y) :=
    ⟨_, _, (Prod.eta (spiralCell n)).symm⟩
  refine ⟨(fourCells x y).map e.symm.toEmbedding, ?_, ?_⟩
  · intro i
    rw [Finset.mem_map_equiv, hxy]
    exact mem_fourCells _ x y
  · calc
      F (spiralCell n) = (fourCells x y).sum F :=
        (congrArg F hxy).trans ((rule x y).trans (sum_fourCells F x y).symm)
      _ = ((fourCells x y).map e.symm.toEmbedding).sum (fun i => F (e i)) := by simp

end SpiralGrid

theorem OMA.solution : OMA.R_oeis_a358337_R1.H1 := by
  obtain ⟨w, hw⟩ := A358337Grid.exists_separating_seed
  let F (p : ℤ × ℤ) := A358337Grid.grid (w false) (w true) p.1 p.2
  refine ⟨fun n => F (OMA.S_oeis_a358337.spiralCell n), SpiralGrid.sumSpiral_of_grid F ?_ ?_⟩
  · exact A358337Grid.grid_injective_of_separating A358337Grid.finsum_bool_rows
      A358337Grid.translated_finite w hw
  · exact A358337Grid.grid_adjacency (w false) (w true)
