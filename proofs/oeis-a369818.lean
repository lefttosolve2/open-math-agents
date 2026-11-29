import OMAStatements.S_oeis_a369818
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# O'Bryant's quartic conjecture

The proof checks signed collision budgets in a mixed radix. The interval
and small-parameter certificates establish every case of the six formulas.
-/

namespace A369818

/-- The weighted sum with room for s copies of a newly proposed term on the negative side. -/
def SignedBudget (h s w v u j : ℤ) : Prop :=
  max w 0 + max v 0 + max u 0 + max j 0 ≤ h ∧
  s + max (-w) 0 + max (-v) 0 + max (-u) 0 + max (-j) 0 ≤ h

private theorem weighted_three_le (v u j a c h : ℤ) (ha : 1 ≤ a) (hc : a ≤ c)
    (hbudget : max v 0 + max u 0 + max j 0 ≤ h) :
    v*c + u*a + j ≤ h*c := by
  have hc₀ : 0 ≤ c := by omega
  have hv := mul_le_mul_of_nonneg_right (le_max_left v 0) hc₀
  have hupos := le_max_right u 0
  have hu := (mul_le_mul_of_nonneg_right (le_max_left u 0) (by omega : 0 ≤ a)).trans
    (mul_le_mul_of_nonneg_left hc hupos)
  have hj : j ≤ max j 0 * c := by
    calc
      j ≤ max j 0 := le_max_left _ _
      _ = max j 0 * 1 := by simp
      _ ≤ max j 0 * c := mul_le_mul_of_nonneg_left (by omega) (le_max_right j 0)
  calc
    v*c + u*a + j ≤ (max v 0 + max u 0 + max j 0)*c := by
      rw [add_mul, add_mul]
      omega
    _ ≤ h*c := mul_le_mul_of_nonneg_right hbudget hc₀

theorem tail_bounds (v u j a c h : ℤ) (ha : 1 ≤ a) (hc : a ≤ c)
    (hp : max v 0 + max u 0 + max j 0 ≤ h)
    (hn : max (-v) 0 + max (-u) 0 + max (-j) 0 ≤ h) :
    -(h*c) ≤ v*c + u*a + j ∧ v*c + u*a + j ≤ h*c := by
  have hn' := weighted_three_le (-v) (-u) (-j) a c h ha hc hn
  simp only [neg_mul] at hn'
  exact ⟨by omega, weighted_three_le v u j a c h ha hc hp⟩

theorem signed_high_coefficient {x w d r t b : ℤ} (hd : 0 < d)
    (hrem : 0 ≤ r ∧ r < d) (htail : -(b*d) < t ∧ t < b*d)
    (heq : x*d + r = w*d + t) :
    x + 1 - b ≤ w ∧ w ≤ x + b := by
  constructor
  · by_contra! hw
    have hc : w + b ≤ x := by omega
    have hh := mul_le_mul_of_nonneg_right hc hd.le
    rw [add_mul] at hh
    omega
  · by_contra! hw
    have hc : x + b + 1 ≤ w := by omega
    have hh := mul_le_mul_of_nonneg_right hc hd.le
    rw [add_mul, add_mul, one_mul] at hh
    omega

theorem signed_second_coefficient {h v₀ v u j c r a : ℤ}
    (ha : 1 ≤ a) (hc : c = h*a + 1) (ha_le : a ≤ c)
    (hr : 0 ≤ r ∧ r < c)
    (hp : max u 0 + max j 0 ≤ h) (hn : max (-u) 0 + max (-j) 0 ≤ h)
    (heq : v₀*c + r = v*c + (u*a+j)) :
    v = v₀ ∨ v = v₀ + 1 := by
  have hb := tail_bounds u j 0 1 a h (by omega) (by omega)
    (by simpa using hp) (by simpa using hn)
  simp only [mul_one, add_zero] at hb
  have hh := signed_high_coefficient (d := c) (b := 1) (by omega) hr
    (by simp; omega) heq
  omega

theorem signed_third_coefficient {h u₀ u j a r : ℤ}
    (ha : a = h + 1) (hh : 0 ≤ h) (hr : 0 ≤ r ∧ r < a)
    (hj : -h ≤ j ∧ j ≤ h) (heq : u₀*a + r = u*a + j) :
    u = u₀ ∨ u = u₀ + 1 := by
  have hu := signed_high_coefficient (d := a) (b := 1) (by omega) hr
    (by simp; omega) heq
  omega

theorem signed_tail_bound {h s w v u j a c d : ℤ}
    (hbudget : SignedBudget h s w v u j) (ha : 1 ≤ a) (hc : a ≤ c) (hcd : c ≤ d) :
    w*d + v*c + u*a + j ≤ h*d := by
  have hb := weighted_three_le v u j a c (h-max w 0) ha hc (by unfold SignedBudget at hbudget; omega)
  have hdc := mul_le_mul_of_nonneg_left hcd (show 0 ≤ h-max w 0 by
    unfold SignedBudget at hbudget
    have hv := le_max_right v 0
    have hu := le_max_right u 0
    have hj := le_max_right j 0
    omega)
  have hw := mul_le_mul_of_nonneg_right (le_max_left w 0) (show 0 ≤ d by omega)
  simp only [sub_mul] at hdc hb
  omega

theorem signed_radix_identity (w v u j delta eps zeta h a c d m e : ℤ)
    (hc : c = h*a+1) (hd : d = m*c+m*a+e) :
    (w+delta)*d + (v-delta*m+eps)*c + (u-delta*m-eps*h+zeta)*a
        + (j-delta*e-eps-zeta*a) =
      w*d + v*c + u*a + j := by
  rw [hd, hc]
  ring

end A369818

namespace A369818

/-- Comparison in a positive radix, with Euclidean remainders on both sides. -/
theorem radix_lt_iff {a p q r s : ℤ} (ha : 0 < a)
    (hr : 0 ≤ r ∧ r < a) (hs : 0 ≤ s ∧ s < a) :
    p*a+r < q*a+s ↔ p < q ∨ p = q ∧ r < s := by
  have step {i k e f : ℤ} (hik : i < k) (he : e < a) (hf : 0 ≤ f) :
      i*a+e < k*a+f := by
    have h := mul_le_mul_of_nonneg_right (show i+1 ≤ k by omega) ha.le
    rw [add_mul, one_mul] at h
    omega
  rcases lt_trichotomy p q with hp | rfl | hq
  · simp [hp, step hp hr.2 hs.1]
  · simp
  · have hn := not_lt_of_ge (step hq hs.2 hr.1).le
    simp [hn, not_lt_of_ge hq.le, ne_of_gt hq]

/-- Canonical three-place tail for the radices c and a. -/
structure CanonicalTail (h a c d m e v u j : ℤ) : Prop where
  v_bounds : 0 ≤ v ∧ v ≤ m
  u_bounds : 0 ≤ u ∧ u ≤ h
  j_bounds : 0 ≤ j ∧ j ≤ h
  last_zero : u = h → j = 0
  final_row : v = m → u*a+j < m*a+e
  middle_bound : 0 ≤ u*a+j ∧ u*a+j < c
  tail_bound : 0 ≤ v*c+u*a+j ∧ v*c+u*a+j < d

theorem canonical_digits {x h a c d m e : ℤ}
    (hh : 0 ≤ h) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+m*a+e) (hlast : m*a+e < c) (hd0 : 0 < d) (hx : d ≤ x) :
    ∃ q v u j, 1 ≤ q ∧ x = q*d+v*c+u*a+j ∧ CanonicalTail h a c d m e v u j := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by rw [hc]; positivity
  let q := x / d
  let r := x % d
  let v := r / c
  let t := r % c
  let u := t / a
  let j := t % a
  have hr : 0 ≤ r ∧ r < d := ⟨Int.emod_nonneg _ hd0.ne', Int.emod_lt_of_pos _ hd0⟩
  have ht : 0 ≤ t ∧ t < c := ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hj : 0 ≤ j ∧ j < a := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hq : 1 ≤ q := Int.le_ediv_of_mul_le hd0 (by simpa using hx)
  have hxr : q*d+r = x := Int.ediv_mul_add_emod _ _
  have hrt : v*c+t = r := Int.ediv_mul_add_emod _ _
  have htj : u*a+j = t := Int.ediv_mul_add_emod _ _
  have hv0 : 0 ≤ v := Int.le_ediv_of_mul_le hc0 (by simp only [zero_mul]; exact hr.1)
  have hu0 : 0 ≤ u := Int.le_ediv_of_mul_le ha0 (by simp only [zero_mul]; exact ht.1)
  have hvm : v ≤ m := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right (show m+1 ≤ v by omega) hc0.le
    rw [add_mul, one_mul] at hp
    omega
  have huh : u ≤ h := by
    by_contra! hlarge
    have hp := mul_le_mul_of_nonneg_right (show h+1 ≤ u by omega) ha0.le
    rw [add_mul, one_mul] at hp
    omega
  refine ⟨q, v, u, j, hq, by omega, ⟨⟨hv0, hvm⟩, ⟨hu0, huh⟩, ⟨hj.1, by omega⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    rw [heq] at htj
    omega
  · intro heq
    rw [heq] at hrt
    omega
  · simpa only [htj] using ht
  · rw [add_assoc, htj, hrt]
    exact hr

theorem canonical_tail_lt {a c v u j V U J : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hj : 0 ≤ j ∧ j < a) (hJ : 0 ≤ J ∧ J < a)
    (hr : 0 ≤ u*a+j ∧ u*a+j < c) (hR : 0 ≤ U*a+J ∧ U*a+J < c) :
    v*c+u*a+j < V*c+U*a+J ↔ v < V ∨ v = V ∧ (u < U ∨ u = U ∧ j < J) := by
  rw [add_assoc, add_assoc, radix_lt_iff hc hr hR, radix_lt_iff ha hj hJ]

/-- An admissible signed representation certifies a one-copy collision. -/
theorem signed_collision_from_offset {h a c d m e q v u j delta eps zeta : ℤ}
    (hc : c = h*a+1) (hd : d = m*c+m*a+e) (hw : 0 ≤ q+delta)
    (hp : (q+delta)+max (v-delta*m+eps) 0+max (u-delta*m-eps*h+zeta) 0+
      max (j-delta*e-eps-zeta*a) 0 ≤ h)
    (hn : max (-(v-delta*m+eps)) 0+max (-(u-delta*m-eps*h+zeta)) 0+
      max (-(j-delta*e-eps-zeta*a)) 0 < h) :
    ∃ w V U J, SignedBudget h 1 w V U J ∧
      q*d+v*c+u*a+j = w*d+V*c+U*a+J := by
  refine ⟨_, _, _, _, ?_, (signed_radix_identity q v u j delta eps zeta h a c d m e hc hd).symm⟩
  simp only [SignedBudget, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), add_zero]
  exact ⟨hp, by omega⟩

end A369818

open scoped BigOperators

namespace A369818

/-- The multiset definition used by the catalog statement. -/
def IsBn (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Multiset.card s = n → Multiset.card t = n → (∀ x ∈ s, x ∈ S) →
    (∀ x ∈ t, x ∈ S) → s.sum = t.sum → s = t

private def bag (n : ℕ) (T : Finset ℕ) (m : ℕ → ℕ) : Multiset ℕ :=
  Multiset.replicate (n - ∑ y ∈ T, m y) 0 + ∑ y ∈ T, Multiset.replicate (m y) y

private theorem bag_card {n : ℕ} {T : Finset ℕ} {m : ℕ → ℕ}
    (hm : ∑ y ∈ T, m y ≤ n) : (bag n T m).card = n := by
  rw [bag, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  omega

private theorem bag_sum (n : ℕ) (T : Finset ℕ) (m : ℕ → ℕ) :
    (bag n T m).sum = ∑ y ∈ T, m y * y := by
  change Multiset.sumAddMonoidHom
    (Multiset.replicate (n - ∑ y ∈ T, m y) 0 + ∑ y ∈ T, Multiset.replicate (m y) y) = _
  rw [map_add, map_sum]
  simp [Multiset.sumAddMonoidHom, Multiset.sum_replicate]

private theorem bag_mem {n x : ℕ} {T : Finset ℕ} {m : ℕ → ℕ}
    (hx : x ∈ bag n T m) : x ∈ insert 0 T := by
  simp only [bag, Multiset.mem_add, Multiset.mem_sum] at hx
  rcases hx with hz | ⟨y, hy, hxy⟩
  · rw [(Multiset.mem_replicate.mp hz).2]
    exact Finset.mem_insert_self 0 T
  · rw [(Multiset.mem_replicate.mp hxy).2]
    exact Finset.mem_insert_of_mem hy

private theorem bag_count {n x : ℕ} {T : Finset ℕ} {m : ℕ → ℕ}
    (hx : x ∈ T) (hx0 : x ≠ 0) : (bag n T m).count x = m x := by
  simp only [bag, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate,
    if_neg (Ne.symm hx0), zero_add]
  calc
    _ = (if x = x then m x else 0) :=
      Finset.sum_eq_single_of_mem x hx (by intro y _ hy; simp [hy])
    _ = m x := by simp

private theorem count_total {T : Finset ℕ} {s : Multiset ℕ}
    (hT : 0 ∉ T) (hs : ∀ x ∈ s, x ∈ insert 0 T) :
    s.count 0 + ∑ y ∈ T, s.count y = s.card := by
  rw [← Finset.sum_insert (f := fun y => s.count y) hT]
  exact Multiset.sum_count_eq_card hs

private theorem count_weighted {T : Finset ℕ} {s : Multiset ℕ}
    (hT : 0 ∉ T) (hs : ∀ x ∈ s, x ∈ insert 0 T) :
    ∑ y ∈ T, s.count y * y = s.sum := by
  have hsupp : s.toFinset ⊆ insert 0 T := by
    intro x hx
    exact hs x (Multiset.mem_toFinset.mp hx)
  have hsum := Finset.sum_multiset_map_count s (fun y => y)
  simp only [Multiset.map_id', nsmul_eq_mul] at hsum
  have htotal : (∑ y ∈ s.toFinset, s.count y * y) =
      ∑ y ∈ insert 0 T, s.count y * y := by
    apply Finset.sum_subset hsupp
    intro y _ hy
    rw [Multiset.count_eq_zero_of_notMem (fun hm => hy (Multiset.mem_toFinset.mpr hm)), zero_mul]
  rw [Finset.sum_insert hT, mul_zero, zero_add] at htotal
  rw [← htotal]
  exact hsum.symm

private theorem cast_integral_part (z : ℤ) : (z.toNat : ℤ) = max z 0 := by omega

/-- Distinct equal-cardinality sums are exactly the balanced signed count vectors.
Zero pads each vector without affecting its weighted sum. -/
theorem multiset_iff_signed (n : ℕ) (T : Finset ℕ) (hT : 0 ∉ T) :
    IsBn n (insert 0 T) ↔
    ∀ z : ℕ → ℤ, (∑ y ∈ T, max (z y) 0) ≤ (n : ℤ) →
      (∑ y ∈ T, max (-z y) 0) ≤ (n : ℤ) →
      (∑ y ∈ T, z y * (y : ℤ)) = 0 → ∀ y ∈ T, z y = 0 := by
  constructor
  · intro h z hzpos hzneg hz x hx
    let p : ℕ → ℕ := fun y => (z y).toNat
    let m : ℕ → ℕ := fun y => (-z y).toNat
    have hp : ∑ y ∈ T, p y ≤ n := by
      exact_mod_cast (show (↑(∑ y ∈ T, p y) : ℤ) ≤ (n : ℤ) by
        push_cast
        simpa [p, cast_integral_part] using hzpos)
    have hm : ∑ y ∈ T, m y ≤ n := by
      exact_mod_cast (show (↑(∑ y ∈ T, m y) : ℤ) ≤ (n : ℤ) by
        push_cast
        simpa [m, cast_integral_part] using hzneg)
    have hpz : ∀ y, ((p y : ℤ) - (m y : ℤ)) = z y := by
      intro y
      dsimp [p, m]
      omega
    have hweights : (bag n T p).sum = (bag n T m).sum := by
      rw [bag_sum, bag_sum]
      apply Int.ofNat_inj.mp
      push_cast
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simpa only [← sub_mul, hpz] using hz
    have heq := h _ _ (bag_card hp) (bag_card hm)
      (fun _ hy => bag_mem hy) (fun _ hy => bag_mem hy) hweights
    have hzero : x ≠ 0 := fun e => hT (e ▸ hx)
    have hcounts := congrArg (Multiset.count x) heq
    rw [bag_count hx hzero, bag_count hx hzero] at hcounts
    simpa [hcounts] using (hpz x).symm
  · intro h s t hs ht hmems hmemt heq
    let z : ℕ → ℤ := fun y => (s.count y : ℤ) - (t.count y : ℤ)
    have htotals := count_total hT hmems
    have htotalt := count_total hT hmemt
    have hsbound : (∑ y ∈ T, max (z y) 0) ≤ (n : ℤ) := by
      calc
        _ ≤ ∑ y ∈ T, (s.count y : ℤ) := Finset.sum_le_sum (by intro y _; dsimp [z]; omega)
        _ ≤ _ := by
          exact_mod_cast (show (∑ y ∈ T, s.count y) ≤ n by omega)
    have htbound : (∑ y ∈ T, max (-z y) 0) ≤ (n : ℤ) := by
      calc
        _ ≤ ∑ y ∈ T, (t.count y : ℤ) := Finset.sum_le_sum (by intro y _; dsimp [z]; omega)
        _ ≤ _ := by
          exact_mod_cast (show (∑ y ∈ T, t.count y) ≤ n by omega)
    have hzweight : (∑ y ∈ T, z y * (y : ℤ)) = 0 := by
      simp only [z, sub_mul, Finset.sum_sub_distrib, ← Nat.cast_mul, ← Nat.cast_sum,
        count_weighted hT hmems, count_weighted hT hmemt, heq, sub_self]
    have hcoef := h z hsbound htbound hzweight
    have hcounts : ∀ y ∈ T, s.count y = t.count y := by
      intro y hy
      have hh := hcoef y hy
      dsimp [z] at hh
      omega
    apply Multiset.ext.mpr
    intro y
    by_cases hy : y ∈ T
    · exact hcounts y hy
    by_cases hy0 : y = 0
    · subst y
      have htots := Finset.sum_congr rfl hcounts
      omega
    · rw [Multiset.count_eq_zero_of_notMem (fun hm => hy (by simpa [hy0] using hmems y hm)),
        Multiset.count_eq_zero_of_notMem (fun hm => hy (by simpa [hy0] using hmemt y hm))]

/-- A failed greedy extension is witnessed by cancelling all common elements and keeping
a positive number of copies of the new value on one side. -/
theorem extension_iff_no_collision {n x : ℕ} {T : Finset ℕ}
    (hT : 0 ∉ T) (hxT : x ∉ T) (hx0 : x ≠ 0) (hprefix : IsBn n (insert 0 T)) :
    IsBn n (insert 0 (insert x T)) ↔
    ∀ (s : ℤ) (z : ℕ → ℤ), 1 ≤ s →
      (∑ y ∈ T, max (z y) 0) ≤ (n : ℤ) →
      s + (∑ y ∈ T, max (-z y) 0) ≤ (n : ℤ) →
      s * (x : ℤ) = ∑ y ∈ T, z y * (y : ℤ) → False := by
  have hTx : 0 ∉ insert x T := by simp [Ne.symm hx0, hT]
  rw [multiset_iff_signed n (insert x T) hTx]
  constructor
  · intro h s z hs hp hm hw
    let z' : ℕ → ℤ := fun y => if y = x then -s else z y
    have hs0 : 0 ≤ s := by omega
    have hnot {y : ℕ} (hy : y ∈ T) : z' y = z y := by
      apply if_neg
      exact fun hxy => hxT (hxy ▸ hy)
    have hpos : ∑ y ∈ T, max (z' y) 0 = ∑ y ∈ T, max (z y) 0 :=
      Finset.sum_congr rfl (by intro y hy; rw [hnot hy])
    have hneg : ∑ y ∈ T, max (-z' y) 0 = ∑ y ∈ T, max (-z y) 0 :=
      Finset.sum_congr rfl (by intro y hy; rw [hnot hy])
    have hweight : ∑ y ∈ T, z' y * (y : ℤ) = ∑ y ∈ T, z y * (y : ℤ) :=
      Finset.sum_congr rfl (by intro y hy; rw [hnot hy])
    have hz : z' x = -s := if_pos rfl
    have hh := h z'
      (by rw [Finset.sum_insert hxT, hz, max_eq_right (by omega : -s ≤ 0), zero_add, hpos]
          exact hp)
      (by rw [Finset.sum_insert hxT, hz, neg_neg, max_eq_left hs0, hneg]
          exact hm)
      (by rw [Finset.sum_insert hxT, hz, hweight, ← hw, neg_mul, neg_add_cancel])
      x (Finset.mem_insert_self _ _)
    omega
  · intro h z hp hm hw
    rw [Finset.sum_insert hxT] at hp hm hw
    by_cases hzx : z x = 0
    · have hs : ∀ y ∈ T, z y = 0 := by
        rw [hzx] at hp hm hw
        simp only [max_self, zero_add, neg_zero, zero_mul] at hp hm hw
        exact (multiset_iff_signed n T hT).mp hprefix z hp hm hw
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hzx
      · exact hs y hy
    have neg_gives_false (b : ℕ → ℤ) (hb : b x < 0)
        (hbp : max (b x) 0 + (∑ y ∈ T, max (b y) 0) ≤ (n : ℤ))
        (hbm : max (-b x) 0 + (∑ y ∈ T, max (-b y) 0) ≤ (n : ℤ))
        (hbw : b x * (x : ℤ) + (∑ y ∈ T, b y * (y : ℤ)) = 0) : False := by
      rw [max_eq_right hb.le, zero_add] at hbp
      rw [max_eq_left (by omega : 0 ≤ -b x)] at hbm
      apply h (-b x) b (by omega) hbp hbm
      rw [neg_mul]
      omega
    exfalso
    by_cases hzneg : z x < 0
    · exact neg_gives_false z hzneg hp hm hw
    · apply neg_gives_false (fun y => -z y) (by omega)
      · exact hm
      · simpa only [neg_neg] using hp
      · simp only [neg_mul, Finset.sum_neg_distrib, ← neg_add, hw, neg_zero]

end A369818

namespace A369818

section

variable {m odd h a c d : ℤ}

private theorem fourth_radices (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : h = 2*m-odd) (ha : a = h+1) (hc : c = h*a+1) :
    1 ≤ a ∧ a ≤ c ∧
      (0 ≤ m+1-odd ∧ m+1-odd < a) ∧
      (0 < (m-odd)*a+(m+1-odd) ∧ (m-odd)*a+(m+1-odd) < c) := by
  have ha1 : 1 ≤ a := by omega
  have hc1 : a ≤ c := by
    have hp := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) (show 0 ≤ a by omega)
    rw [one_mul] at hp
    omega
  have hj : 0 ≤ m+1-odd ∧ m+1-odd < a := by omega
  refine ⟨ha1, hc1, hj, ?_, ?_⟩
  · have h := mul_nonneg (show 0 ≤ m-odd by omega) (show 0 ≤ a by omega)
    omega
  · rw [hc]
    apply (radix_lt_iff (by omega : 0 < a) hj (by omega : 0 ≤ (1 : ℤ) ∧ 1 < a)).mpr
    omega

theorem fourth_no_signed_collision (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : h = 2*m-odd) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+(m-odd)*a+(m+1-odd))
    {s v u j : ℤ} (hs : 1 ≤ s) (hb : SignedBudget h s 0 v u j)
    (heq : s*d = v*c+u*a+j) : False := by
  obtain ⟨ha1, hc1, hjcan, hr0, hr⟩ := fourth_radices hm ho hh ha hc
  have hc0 : 0 ≤ c := by omega
  have hmc := mul_nonneg (show 0 ≤ m by omega) hc0
  have hd0 : 0 ≤ d := by omega
  have hp := mul_le_mul_of_nonneg_right (show h ≤ 2*m by omega) hc0
  rw [mul_assoc] at hp
  have hshort : h*c < 2*d := by omega
  have htail := signed_tail_bound (d := c) hb ha1 hc1 le_rfl
  simp only [zero_mul, zero_add] at htail
  have hs1 : s = 1 := by
    by_contra! hne
    have hst := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hd0
    omega
  subst s
  simp only [one_mul] at heq
  unfold SignedBudget at hb
  simp only [max_self, neg_zero, zero_add, add_zero] at hb
  have hvp := le_max_right v 0
  have hvm := le_max_right (-v) 0
  have hup := le_max_right u 0
  have hum := le_max_right (-u) 0
  have hjp := le_max_right j 0
  have hjm := le_max_right (-j) 0
  have hjs : -h ≤ j ∧ j ≤ h := by omega
  have hv := signed_second_coefficient (h := h) (v₀ := m) (v := v) (u := u) (j := j)
    ha1 hc hc1 ⟨hr0.le, hr⟩ (by omega) (by omega) (by linear_combination heq - hd)
  rcases hv with hv | hv
  · rw [hv] at heq hb
    have hu := signed_third_coefficient (h := h) (u₀ := m-odd) (u := u) (j := j) ha
      (by omega) hjcan hjs (by linear_combination heq - hd)
    rcases hu with hu | hu
    · have hj : j = m+1-odd := by rw [hu] at heq; linear_combination hd - heq
      rw [hu, hj] at hb
      omega
    · have hj : j = m+1-odd-a := by rw [hu] at heq; linear_combination hd - heq
      rw [hu, hj] at hb
      omega
  · rw [hv] at heq hb
    have hjcan' : 0 ≤ m-odd ∧ m-odd < a := by omega
    have hu := signed_third_coefficient (h := h) (u₀ := m-odd-h) (u := u) (j := j) ha
      (by omega) hjcan' hjs (by linear_combination heq - hd + hc)
    rcases hu with hu | hu
    · have hj : j = m-odd := by rw [hu] at heq; linear_combination hd - heq - hc
      rw [hu, hj] at hb
      omega
    · have hj : j = m-odd-a := by rw [hu] at heq; linear_combination hd - heq - hc
      rw [hu, hj] at hb
      omega

theorem fourth_has_signed_collision (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : h = 2*m-odd) (ha : a = h+1) (hc : c = h*a+1)
    (hd : d = m*c+(m-odd)*a+(m+1-odd))
    {x : ℤ} (hlo : c < x) (hhi : x < d) :
    ∃ V U J, SignedBudget h 1 0 V U J ∧ x = V*c+U*a+J := by
  obtain ⟨ha1, hc1, hjcan, hr0, hr⟩ := fourth_radices hm ho hh ha hc
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  let v := x / c
  let t := x % c
  let u := t / a
  let j := t % a
  have ht : 0 ≤ t ∧ t < c := ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hj : 0 ≤ j ∧ j < a := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hxr : v*c+t = x := Int.ediv_mul_add_emod _ _
  have htj : u*a+j = t := Int.ediv_mul_add_emod _ _
  have hv : 1 ≤ v := Int.le_ediv_of_mul_le hc0 (by simpa using hlo.le)
  have hu : 0 ≤ u := Int.le_ediv_of_mul_le ha0 (by simp only [zero_mul]; exact ht.1)
  have hcmp := (radix_lt_iff (p := v) (q := m) hc0 ht ⟨hr0.le, hr⟩).mp (by omega)
  have hu' : u ≤ h := by
    have hcmp' := (radix_lt_iff (p := u) (q := h) ha0 hj
      (by omega : 0 ≤ (1 : ℤ) ∧ 1 < a)).mp (by omega)
    omega
  have hlast : v = m → u < m-odd ∨ u = m-odd ∧ j < m+1-odd := by
    intro heq
    apply (radix_lt_iff ha0 hj hjcan).mp
    omega
  have hvm : v ≤ m := by omega
  have hcase :
      SignedBudget h 1 0 v u j ∨
      SignedBudget h 1 0 v (u+1) (j-a) ∨
      SignedBudget h 1 0 (v+1) (u-h) (j-1) ∨
      SignedBudget h 1 0 (v+1) (u-h+1) (j-1-a) := by
    clear_value v u j
    clear hxr htj hhi hlo hcmp ht t x
    unfold SignedBudget
    have hv₀ : 0 ≤ v := by omega
    have hv₁ : 0 ≤ v+1 := by omega
    have hu₀ : 0 ≤ u+1 := by omega
    have hj₁ : j-a ≤ 0 := by omega
    have hj₂ : j-1-a ≤ 0 := by omega
    have hu₁ : u-h ≤ 0 := by omega
    simp only [max_self, neg_zero, zero_add, add_zero, max_eq_left hv₀, max_eq_left hv₁,
      max_eq_left hu, max_eq_left hu₀, max_eq_left hj.1, max_eq_right (neg_nonpos.mpr hv₀),
      max_eq_right (neg_nonpos.mpr hv₁), max_eq_right (neg_nonpos.mpr hu),
      max_eq_right (neg_nonpos.mpr hu₀), max_eq_right (neg_nonpos.mpr hj.1),
      max_eq_right hj₁, max_eq_right hj₂, max_eq_right hu₁, max_eq_left (neg_nonneg.mpr hj₁),
      max_eq_left (neg_nonneg.mpr hj₂), max_eq_left (neg_nonneg.mpr hu₁)]
    omega
  rcases hcase with hb | hb | hb | hb
  · exact ⟨v, u, j, hb, by omega⟩
  · exact ⟨v, u+1, j-a, hb, by linear_combination -hxr-htj⟩
  · exact ⟨v+1, u-h, j-1, hb, by linear_combination -hxr-htj-hc⟩
  · exact ⟨v+1, u-h+1, j-1-a, hb, by linear_combination -hxr-htj-hc⟩

end

end A369818

namespace A369818

/-- The greedy list recurrence from the exact catalog statement. -/
noncomputable def greedy (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let L := greedy n k
    L ++ [sInf {x : ℕ | (∀ y ∈ L, y < x) ∧ IsBn n (insert x L.toFinset)}]

theorem greedy_step {n k x : ℕ} {L : List ℕ} (hL : greedy n k = L)
    (hx : ∀ y ∈ L, y < x) (hvalid : IsBn n (insert x L.toFinset))
    (hminimal : ∀ t < x, (∀ y ∈ L, y < t) → ¬ IsBn n (insert t L.toFinset)) :
    greedy n (k+1) = L ++ [x] := by
  let S := {y : ℕ | (∀ z ∈ L, z < y) ∧ IsBn n (insert y L.toFinset)}
  have hxS : x ∈ S := ⟨hx, hvalid⟩
  have hinf : sInf S ∈ S := Nat.sInf_mem ⟨x, hxS⟩
  have hmin : x ≤ sInf S := by
    by_contra! h
    exact hminimal _ h hinf.1 hinf.2
  have heq := (Nat.sInf_le hxS).antisymm hmin
  rw [greedy, hL, heq]

private theorem bn_zero (h : ℕ) : IsBn h {0} := by
  simpa using (multiset_iff_signed h ∅ (by simp)).2 (by simp)

private theorem bn_one (h : ℕ) : IsBn h {0, 1} := by
  have hzero : IsBn h (insert (0 : ℕ) ∅) := by simpa using bn_zero h
  apply (extension_iff_no_collision (T := ∅) (x := 1) (by simp) (by simp) (by decide) hzero).2
  intro s z hs _ _ heq
  simp at heq
  omega

private theorem bn_a (h : ℕ) (hh : 1 ≤ h) : IsBn h {0, h+1, 1} := by
  apply (extension_iff_no_collision (T := {1}) (x := h+1)
    (by simp) (by simp; omega) (by omega) (bn_one h)).2
  intro s z hs hp hn heq
  simp only [Finset.sum_singleton, Nat.cast_one, mul_one, Nat.cast_add] at hp hn heq
  have hge := mul_le_mul_of_nonneg_right hs (show (0 : ℤ) ≤ (h : ℤ)+1 by omega)
  simp only [one_mul] at hge
  omega

private theorem not_bn_before_a {h x : ℕ} (hx : 1 < x) (hhi : x < h+1) :
    ¬ IsBn h {0,x,1} := by
  intro hbad
  have solve := (extension_iff_no_collision (T := {1}) (x := x)
    (by simp) (by simp; omega) (by omega) (bn_one h)).1 hbad
  apply solve 1 (fun _ => (x : ℤ)) le_rfl
  · simp only [Finset.sum_singleton]
    omega
  · simp only [Finset.sum_singleton]
    omega
  · simp

private theorem bn_c (h : ℕ) (hh : 1 ≤ h) :
    IsBn h {0, h*(h+1)+1, h+1, 1} := by
  let A := h+1
  let C := h*A+1
  have hA : A ≠ 1 := by dsimp [A]; omega
  have hC : A < C := by
    have hh1 := Nat.mul_le_mul_right A hh
    dsimp [C]
    omega
  have hc1 : C ≠ 1 := by dsimp [A] at hC; omega
  apply (extension_iff_no_collision (T := {A,1}) (x := C)
    (by simp [A]) (by simp [ne_of_gt hC, hc1]) (by omega) (bn_a h hh)).2
  intro s z hs hp hn heq
  simp only [Finset.sum_insert (by simpa using hA : A ∉ ({1} : Finset ℕ)),
    Finset.sum_singleton, Nat.cast_one, mul_one] at hp hn heq
  have hhb : SignedBudget (h : ℤ) s 0 0 (z A) (z 1) := by
    simpa [SignedBudget, add_assoc] using And.intro hp hn
  have ha1 : (1 : ℤ) ≤ (A : ℤ) := by dsimp [A]; omega
  have hb := signed_tail_bound (d := (A : ℤ)) hhb ha1 le_rfl le_rfl
  simp only [zero_mul, zero_add] at hb
  have hge := mul_le_mul_of_nonneg_right hs (show (0 : ℤ) ≤ (C : ℤ) by omega)
  simp only [one_mul] at hge
  have hCexpr : (C : ℤ) = (h : ℤ)*(A : ℤ)+1 := rfl
  omega

private theorem not_bn_before_c {h x : ℕ} (hh : 1 ≤ h) (hx : h+1 < x)
    (hhi : x < h*(h+1)+1) : ¬ IsBn h {0,x,h+1,1} := by
  intro hbad
  let A := h+1
  have hA : A ≠ 1 := by dsimp [A]; omega
  have hxA : x ≠ A := by dsimp [A]; omega
  have hx1 : x ≠ 1 := by omega
  have solve := (extension_iff_no_collision (T := {A,1}) (x := x)
    (by simp [A]) (by simp [hxA,hx1]) (by omega) (bn_a h hh)).1 hbad
  have witness {u j : ℤ} (hp : max u 0 + max j 0 ≤ (h : ℤ))
      (hn : 1+max (-u) 0+max (-j) 0 ≤ (h : ℤ))
      (heq : (x : ℤ) = u*(A : ℤ)+j) : False := by
    let z : ℕ → ℤ := fun y => if y = A then u else j
    have expand (f : ℤ → ℤ) : ∑ y ∈ ({A,1} : Finset ℕ), f (z y) = f u + f j := by
      simp [Finset.sum_insert, z, hA, Ne.symm hA]
    apply solve 1 z le_rfl
    · rw [expand (fun k => max k 0)]
      exact hp
    · rw [expand (fun k => max (-k) 0)]
      omega
    · simp [Finset.sum_insert, z, hA, Ne.symm hA, heq]
  let q : ℤ := (x : ℤ)/(A : ℤ)
  let r : ℤ := (x : ℤ)%(A : ℤ)
  have ha0 : 0 < (A : ℤ) := by dsimp [A]; omega
  have hr : 0 ≤ r ∧ r < (A : ℤ) := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hq : 1 ≤ q := Int.le_ediv_of_mul_le ha0 (by dsimp [A]; simp only [one_mul]; omega)
  have hqr : q*(A : ℤ)+r = (x : ℤ) := Int.ediv_mul_add_emod _ _
  have hA' : (A : ℤ) = (h : ℤ)+1 := rfl
  have hcomp := (radix_lt_iff (p := q) (q := (h : ℤ)) ha0 hr
    (by omega : 0 ≤ (1 : ℤ) ∧ 1 < (A : ℤ))).mp (show q*(A : ℤ)+r < (h : ℤ)*(A : ℤ)+1 by
      rw [hqr]
      exact_mod_cast hhi)
  by_cases hp : q+r ≤ (h : ℤ)
  · exact witness (u := q) (j := r) (by omega) (by omega) hqr.symm
  · exact witness (u := q+1) (j := r-(A : ℤ)) (by omega) (by omega) (by linear_combination -hqr)

theorem greedy_three (h : ℕ) (hh : 1 ≤ h) :
    greedy h 4 = [0,1,h+1,h*(h+1)+1] ∧ IsBn h {0,1,h+1,h*(h+1)+1} := by
  have h₀ : greedy h 1 = [0] := greedy_step (k := 0) (L := []) rfl (by simp)
    (by simpa using bn_zero h) (by omega)
  have h₁ : greedy h 2 = [0,1] := by
    apply greedy_step h₀ (by simp)
    · convert bn_one h using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
    · simp
  have h₂ : greedy h 3 = [0,1,h+1] := by
    apply greedy_step h₁ (by simp; omega)
    · convert bn_a h hh using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
    · intro t ht hp hb
      apply not_bn_before_a (hp 1 (by simp)) ht
      convert hb using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
  constructor
  · apply greedy_step h₂
    · have hg := Nat.mul_le_mul_right (h+1) hh
      simp
      omega
    · convert bn_c h hh using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
    · intro t ht hp hb
      apply not_bn_before_c hh (hp (h+1) (by simp)) ht
      convert hb using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
  · convert bn_c h hh using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]

end A369818

namespace A369818

private theorem collision_three_iff {h A C x : ℕ} (ha : 1 < A) (hc : A < C) (hx : C < x)
    (hp : IsBn h {0,C,A,1}) :
    IsBn h {0,x,C,A,1} ↔
    ∀ s v u j : ℤ, 1 ≤ s → SignedBudget (h : ℤ) s 0 v u j →
      s*(x : ℤ) = v*(C : ℤ)+u*(A : ℤ)+j → False := by
  have hC : C ∉ ({A,1} : Finset ℕ) := by simp; omega
  have hA : A ∉ ({1} : Finset ℕ) := by simp; omega
  have he := extension_iff_no_collision (T := {C,A,1}) (x := x)
    (by simp; omega) (by simp; omega) (by omega) hp
  rw [he]
  constructor
  · intro ht s v u j hs hb hxform
    let z : ℕ → ℤ := fun y => if y = C then v else if y = A then u else j
    apply ht s z hs
    · simpa [z, Finset.sum_insert hC, Finset.sum_insert hA,
        show A ≠ C by omega, show 1 ≠ C by omega, show 1 ≠ A by omega, add_assoc]
        using hb.1
    · simpa [z, Finset.sum_insert hC, Finset.sum_insert hA,
        show A ≠ C by omega, show 1 ≠ C by omega, show 1 ≠ A by omega, add_assoc]
        using hb.2
    · simpa [z, Finset.sum_insert hC, Finset.sum_insert hA,
        show A ≠ C by omega, show 1 ≠ C by omega, show 1 ≠ A by omega, add_assoc]
        using hxform
  · intro ht s z hs hzp hzm hzw
    apply ht s (z C) (z A) (z 1) hs
    · simp only [Finset.sum_insert hC, Finset.sum_insert hA, Finset.sum_singleton] at hzp hzm
      simpa [SignedBudget, add_assoc] using And.intro hzp hzm
    · simpa [Finset.sum_insert hC, Finset.sum_insert hA, add_assoc] using hzw

private theorem collision_four_iff {h A C D x : ℕ}
    (ha : 1 < A) (hc : A < C) (hd : C < D) (hx : D < x)
    (hp : IsBn h {0,D,C,A,1}) :
    IsBn h {0,x,D,C,A,1} ↔
    ∀ s w v u j : ℤ, 1 ≤ s → SignedBudget (h : ℤ) s w v u j →
      s*(x : ℤ) = w*(D : ℤ)+v*(C : ℤ)+u*(A : ℤ)+j → False := by
  have hD : D ∉ ({C,A,1} : Finset ℕ) := by simp; omega
  have hC : C ∉ ({A,1} : Finset ℕ) := by simp; omega
  have hA : A ∉ ({1} : Finset ℕ) := by simp; omega
  have he := extension_iff_no_collision (T := {D,C,A,1}) (x := x)
    (by simp; omega) (by simp; omega) (by omega) hp
  rw [he]
  constructor
  · intro ht s w v u j hs hb hxform
    let z : ℕ → ℤ := fun y => if y = D then w else if y = C then v else if y = A then u else j
    have hCD : C ≠ D := by omega
    have hAD : A ≠ D := by omega
    have h1D : 1 ≠ D := by omega
    have hAC : A ≠ C := by omega
    have h1C : 1 ≠ C := by omega
    have h1A : 1 ≠ A := by omega
    apply ht s z hs
    · simpa [z, Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        hCD, hAD, h1D, hAC, h1C, h1A, add_assoc] using hb.1
    · simpa [z, Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        hCD, hAD, h1D, hAC, h1C, h1A, add_assoc] using hb.2
    · simpa [z, Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        hCD, hAD, h1D, hAC, h1C, h1A, add_assoc] using hxform
  · intro ht s z hs hzp hzm hzw
    apply ht s (z D) (z C) (z A) (z 1) hs
    · simp only [Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        Finset.sum_singleton] at hzp hzm
      simpa [SignedBudget, add_assoc] using And.intro hzp hzm
    · simpa [Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA, add_assoc] using hzw

theorem greedy_four (h D : ℕ) (m odd : ℤ) (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : (h : ℤ) = 2*m-odd)
    (hd : (D : ℤ) = m*(↑(h*(h+1)+1) : ℤ)+(m-odd)*(↑(h+1) : ℤ)+(m+1-odd)) :
    greedy h 5 = [0,1,h+1,h*(h+1)+1,D] ∧ IsBn h {0,D,h*(h+1)+1,h+1,1} := by
  let A := h+1
  let C := h*A+1
  have hpos : 1 ≤ h := by omega
  obtain ⟨hgreedy, hbn⟩ := greedy_three h hpos
  have ha : 1 < A := by dsimp [A]; omega
  have hc : A < C := by
    have hh1 := Nat.mul_le_mul_right A hpos
    dsimp [C]; omega
  have hD : C < D := by
    have hmC := mul_le_mul_of_nonneg_right hm (show 0 ≤ (C : ℤ) by omega)
    have hmA := mul_nonneg (show 0 ≤ m-odd by omega) (show 0 ≤ (A : ℤ) by omega)
    simp only [one_mul] at hmC
    change (D : ℤ) = m*(C : ℤ)+(m-odd)*(A : ℤ)+(m+1-odd) at hd
    omega
  have hprefix : IsBn h {0,C,A,1} := by
    convert hbn using 1 <;> ext y <;> simp [A,C,or_comm,or_left_comm,or_assoc]
  have hvalid : IsBn h {0,D,C,A,1} := (collision_three_iff ha hc hD hprefix).2 (by
    intro s v u j hs hb heq
    exact fourth_no_signed_collision hm ho hh rfl rfl hd hs hb heq)
  refine ⟨?_, hvalid⟩
  apply greedy_step hgreedy
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  · convert hvalid using 1 <;> ext y <;> simp [A,C,or_comm,or_left_comm,or_assoc]
  · intro x hx hmem hbnx
    have hxlo : C < x := hmem C (by simp [A,C])
    have hb : IsBn h {0,x,C,A,1} := by
      convert hbnx using 1 <;> ext y <;> simp [A,C,or_comm,or_left_comm,or_assoc]
    obtain ⟨v,u,j,hbudget,hform⟩ := fourth_has_signed_collision (a := (A : ℤ)) (c := (C : ℤ)) (x := (x : ℤ)) hm ho hh rfl rfl hd
      (by exact_mod_cast hxlo) (by exact_mod_cast hx)
    exact (collision_three_iff ha hc hxlo hprefix).mp hb 1 v u j le_rfl hbudget (by simpa only [one_mul] using hform)

theorem greedy_five {h A C D X : ℕ}
    (ha : 1 < A) (hc : A < C) (hd : C < D) (hx : D < X)
    (hgreedy : greedy h 5 = [0,1,A,C,D])
    (hprefix : IsBn h {0,D,C,A,1})
    (hvalid : ∀ s w v u j : ℤ, 1 ≤ s → SignedBudget (h : ℤ) s w v u j →
      s*(X : ℤ) = w*(D : ℤ)+v*(C : ℤ)+u*(A : ℤ)+j → False)
    (hinterior : ∀ x : ℤ, (D : ℤ) < x → x < (X : ℤ) →
      ∃ w v u j, SignedBudget (h : ℤ) 1 w v u j ∧
        x = w*(D : ℤ)+v*(C : ℤ)+u*(A : ℤ)+j) :
    greedy h 6 = [0,1,A,C,D,X] := by
  apply greedy_step hgreedy
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
  · have h := (collision_four_iff ha hc hd hx hprefix).2 hvalid
    convert h using 1 <;> ext y <;> simp [or_comm,or_left_comm,or_assoc]
  · intro x hxmid hmem hbnx
    have hlow : D < x := hmem D (by simp)
    have hb : IsBn h {0,x,D,C,A,1} := by
      convert hbnx using 1 <;> ext y <;> simp [or_comm,or_left_comm,or_assoc]
    obtain ⟨w,v,u,j,hbudget,hform⟩ := hinterior x (by exact_mod_cast hlow) (by exact_mod_cast hxmid)
    exact (collision_four_iff ha hc hd hlow hprefix).mp hb 1 w v u j le_rfl hbudget (by simpa only [one_mul] using hform)

end A369818

namespace A369818

instance (h s w v u j : ℤ) : Decidable (SignedBudget h s w v u j) := by
  unfold SignedBudget
  infer_instance

/-- The signed coefficient choices left by the radix inequalities for s=1. -/
def candidates (a c d x : ℤ) : List (ℤ × ℤ × ℤ × ℤ) :=
  ([-1,0,1,2] : List ℤ).flatMap fun δ =>
    let w := x/d+δ
    let r := x-w*d
    ([0,1] : List ℤ).flatMap fun ε =>
      let v := r/c+ε
      let t := r-v*c
      ([0,1] : List ℤ).map fun ζ =>
        let u := t/a+ζ
        (w,v,u,t-u*a)

private theorem candidates_sound {a c d x w v u j : ℤ}
    (hmem : (w,v,u,j) ∈ candidates a c d x) : x = w*d+v*c+u*a+j := by
  simp only [candidates, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨δ, _, ε, _, ζ, _, h⟩ := hmem
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  ring

private theorem candidates_complete {h a c d x w v u j : ℤ}
    (ha : a = h+1) (ha1 : 1 ≤ a) (hc : c = h*a+1) (hac : a ≤ c)
    (hd : 0 < d) (hshort : h*c < 2*d) (hb : SignedBudget h 1 w v u j)
    (heq : x = w*d+v*c+u*a+j) : (w,v,u,j) ∈ candidates a c d x := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hh : 0 ≤ h := by omega
  unfold SignedBudget at hb
  have hwp := le_max_right w 0
  have hwm := le_max_right (-w) 0
  have hvp := le_max_right v 0
  have hvm := le_max_right (-v) 0
  have hup := le_max_right u 0
  have hum := le_max_right (-u) 0
  have hjp := le_max_right j 0
  have hjm := le_max_right (-j) 0
  have htail := tail_bounds v u j a c h ha1 hac (by omega) (by omega)
  have hxrem : 0 ≤ x%d ∧ x%d < d := ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  have hxd := Int.ediv_mul_add_emod x d
  have hwd := signed_high_coefficient (x := x/d) (b := 2) (w := w) (t := v*c+u*a+j) hd hxrem
    (by omega) (by omega)
  let r := x-w*d
  have hrc := Int.ediv_mul_add_emod r c
  have hr : 0 ≤ r%c ∧ r%c < c := ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hvd := signed_second_coefficient (h := h) (v₀ := r/c) (v := v) (u := u) (j := j)
    ha1 hc hac hr (by omega) (by omega) (by dsimp [r] at *; omega)
  let t := r-v*c
  have hta := Int.ediv_mul_add_emod t a
  have ht : 0 ≤ t%a ∧ t%a < a := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hud := signed_third_coefficient (h := h) (u₀ := t/a) (u := u) (j := j) ha hh ht
    (by omega) (by dsimp [r,t] at *; omega)
  simp only [candidates, List.mem_flatMap, List.mem_map]
  refine ⟨w-x/d, by simp; omega, ?_⟩
  have hw : x/d+(w-x/d) = w := by omega
  simp only [hw]
  change ∃ ε ∈ ([0,1] : List ℤ), ∃ ζ ∈ ([0,1] : List ℤ),
    (w, r/c+ε, (r-(r/c+ε)*c)/a+ζ, r-(r/c+ε)*c-((r-(r/c+ε)*c)/a+ζ)*a) = (w,v,u,j)
  refine ⟨v-r/c, by simp; omega, ?_⟩
  have hv : r/c+(v-r/c) = v := by omega
  simp only [hv]
  refine ⟨u-t/a, by simp; omega, ?_⟩
  have hu : t/a+(u-t/a) = u := by omega
  change (w,v,t/a+(u-t/a),t-(t/a+(u-t/a))*a) = (w,v,u,j)
  rw [hu]
  have hj : t-u*a = j := by dsimp [r,t]; omega
  rw [hj]

def oneCopy (h a c d x : ℤ) : Bool :=
  (candidates a c d x).any fun (w,v,u,j) => decide (SignedBudget h 1 w v u j)

theorem checked_collision {h a c d x : ℤ} (hyes : oneCopy h a c d x = true) :
    ∃ w v u j, SignedBudget h 1 w v u j ∧ x = w*d+v*c+u*a+j := by
  obtain ⟨⟨w,v,u,j⟩, hmem, hb⟩ := List.any_eq_true.mp hyes
  exact ⟨w,v,u,j,of_decide_eq_true hb,candidates_sound hmem⟩

theorem checked_no_collision {h a c d x : ℤ} (ha : a = h+1) (ha1 : 1 ≤ a)
    (hc : c = h*a+1) (hac : a ≤ c) (hcd : c ≤ d) (hshort : h*c < 2*d)
    (hx0 : 0 ≤ x) (hlong : h*d < 2*x) (hno : oneCopy h a c d x = false) :
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro s w v u j hs hb heq
  have htail := signed_tail_bound hb ha1 hac hcd
  have hs1 : s = 1 := by
    by_contra! hne
    have hst := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx0
    omega
  subst s
  simp only [one_mul] at heq
  have hmem := candidates_complete ha ha1 hc hac (show 0 < d by omega) hshort hb heq
  have hone : oneCopy h a c d x = true := List.any_eq_true.mpr
    ⟨(w,v,u,j),hmem,decide_eq_true hb⟩
  rw [hno] at hone
  cases hone

theorem checked_collision_block {h a c d : ℤ} {lo size : ℕ}
    (hcheck : (List.range size).all (fun k => oneCopy h a c d ((lo : ℤ)+(k : ℤ))) = true)
    {x : ℤ} (hlo : (lo : ℤ) ≤ x) (hhi : x < (lo : ℤ)+(size : ℤ)) :
    ∃ w v u j, SignedBudget h 1 w v u j ∧ x = w*d+v*c+u*a+j := by
  let k : ℕ := (x-(lo : ℤ)).toNat
  have hk : k < size := by dsimp [k]; omega
  have hx : x=(lo : ℤ)+(k : ℤ) := by dsimp [k]; omega
  rw [hx]
  exact checked_collision (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk))

end A369818

namespace A369818

def Budget (h w v u j : ℤ) : Prop :=
  w + max v 0 + max u 0 + max j 0 ≤ h ∧
  max (-v) 0 + max (-u) 0 + max (-j) 0 < h

set_option maxHeartbeats 9000000 in
theorem cover_0_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 0))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 0))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 0))
    (_hc : u = (6 * n + 0) → j = 0)
    (_hd : v = (3 * n + 0) → u < (3 * n + 0) ∨ u = (3 * n + 0) ∧ j < (3 * n + 0) + 1) :
    Budget (6 * n + 0) ((4 * n - 1) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 0) (v - (0 * n - 1)) (u - (6 * n - 1)) (j - (6 * n + 2)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 0)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 1) (v - (3 * n + 0)) (u - (3 * n + 0)) (j - (3 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 1) (v - (3 * n + 0)) (u - (3 * n - 1)) (j - (9 * n + 2)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 1) (v - (3 * n - 1)) (u - (9 * n + 0)) (j - (3 * n + 2)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 2) (v - (6 * n + 1)) (u - (0 * n + 1)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 2) (v - (6 * n + 1)) (u - (0 * n + 0)) (j - (6 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 2) (v - (6 * n + 0)) (u - (6 * n + 1)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n - 1) + 2) (v - (6 * n + 0)) (u - (6 * n + 0)) (j - (6 * n + 2)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n - 1)
  · by_cases H_1_0 : u < (0 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_2 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
    · by_cases H_1_1 : u < (3 * n - 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_2 : u < (3 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_3 : u < (6 * n - 1)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_4 : u < (6 * n + 0)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
  · by_cases H_0_1 : v < (3 * n + 0)
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_1 : u < (3 * n - 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_2 : u < (3 * n + 0)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_3 : u < (6 * n - 1)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_1_4 : u < (6 * n + 0)
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 2)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 2)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_1 : u < (3 * n - 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_2 : u < (3 * n + 0)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_3 : u < (6 * n - 1)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_1_4 : u < (6 * n + 0)
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 2)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 2)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_0_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 0))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 0))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 0))
    (_hc : u = (6 * n + 0) → j = 0)
    (_hd : v = (3 * n + 0) → u < (3 * n + 0) ∨ u = (3 * n + 0) ∧ j < (3 * n + 0) + 1)
    (htop : v < (1 * n + 0) ∨ v = (1 * n + 0) ∧ (u < (1 * n + 0) ∨ u = (1 * n + 0) ∧ j < (1 * n + 1))) :
    Budget (6 * n + 0) ((4 * n + 0) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n + 0) + 0) (v - (0 * n - 1)) (u - (6 * n - 1)) (j - (6 * n + 2)) ∨
    Budget (6 * n + 0) ((4 * n + 0) + 0) (v - (0 * n - 1)) (u - (6 * n + 0)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 0) ((4 * n + 0) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 0) ((4 * n + 0) + 1) (v - (3 * n + 0)) (u - (3 * n + 0)) (j - (3 * n + 1)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 0)
  · by_cases H_1_0 : u < (3 * n + 0)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n - 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
  · by_cases H_1_0 : u < (3 * n + 0)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n - 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_1_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 1))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 1))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 1))
    (_hc : u = (6 * n + 1) → j = 0)
    (_hd : v = (3 * n + 1) → u < (3 * n + 1) - 1 ∨ u = (3 * n + 1) - 1 ∧ j < (6 * n + 1) + 1 - (3 * n + 1)) :
    Budget (6 * n + 1) ((4 * n - 1) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 2)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 0)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 1)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 1) (v - (3 * n + 1)) (u - (3 * n + 0)) (j - (3 * n + 1)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 1) (v - (3 * n + 1)) (u - (3 * n - 1)) (j - (9 * n + 3)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 1) (v - (3 * n + 0)) (u - (9 * n + 1)) (j - (3 * n + 2)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 2) (v - (6 * n + 3)) (u - (0 * n + 0)) (j - (0 * n - 1)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 2) (v - (6 * n + 3)) (u - (0 * n - 1)) (j - (6 * n + 1)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 2) (v - (6 * n + 2)) (u - (6 * n + 1)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 1) ((4 * n - 1) + 2) (v - (6 * n + 2)) (u - (6 * n + 0)) (j - (6 * n + 2)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 0)
  · by_cases H_1_0 : u < (3 * n - 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_2 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_3 : j < (6 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
    · by_cases H_1_1 : u < (3 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_2 : u < (6 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_3 : u < (6 * n + 1)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
  · by_cases H_0_1 : v < (3 * n + 1)
    · by_cases H_1_0 : u < (3 * n - 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_1 : u < (3 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_2 : u < (6 * n + 0)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_1_3 : u < (6 * n + 1)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 1)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 1)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
    · by_cases H_1_0 : u < (3 * n - 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_1 : u < (3 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_2 : u < (6 * n + 0)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 1)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_1_3 : u < (6 * n + 1)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 1)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 1)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_1_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 1))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 1))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 1))
    (_hc : u = (6 * n + 1) → j = 0)
    (_hd : v = (3 * n + 1) → u < (3 * n + 1) - 1 ∨ u = (3 * n + 1) - 1 ∧ j < (6 * n + 1) + 1 - (3 * n + 1))
    (htop : v < (1 * n + 1) ∨ v = (1 * n + 1) ∧ (u < (1 * n + 0) ∨ u = (1 * n + 0) ∧ j < (5 * n + 2))) :
    Budget (6 * n + 1) ((4 * n + 0) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 2)) ∨
    Budget (6 * n + 1) ((4 * n + 0) + 0) (v - (0 * n - 1)) (u - (6 * n + 0)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 1) ((4 * n + 0) + 0) (v - (0 * n - 1)) (u - (6 * n + 1)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 1) ((4 * n + 0) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 1) ((4 * n + 0) + 1) (v - (3 * n + 1)) (u - (3 * n + 0)) (j - (3 * n + 1)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 1)
  · by_cases H_1_0 : u < (3 * n + 0)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
  · by_cases H_1_0 : u < (3 * n + 0)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_2_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 1))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 2))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 2))
    (_hc : u = (6 * n + 2) → j = 0)
    (_hd : v = (3 * n + 1) → u < (3 * n + 1) ∨ u = (3 * n + 1) ∧ j < (3 * n + 1) + 1) :
    Budget (6 * n + 2) ((4 * n + 0) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 0) (v - (0 * n - 1)) (u - (6 * n + 1)) (j - (6 * n + 4)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 0) (v - (0 * n - 1)) (u - (6 * n + 2)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 1) (v - (3 * n + 1)) (u - (3 * n + 1)) (j - (3 * n + 2)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 1) (v - (3 * n + 1)) (u - (3 * n + 0)) (j - (9 * n + 5)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 1) (v - (3 * n + 0)) (u - (9 * n + 3)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 2) (v - (6 * n + 3)) (u - (0 * n + 1)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 2) (v - (6 * n + 3)) (u - (0 * n + 0)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 2) (v - (6 * n + 2)) (u - (6 * n + 3)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 2) ((4 * n + 0) + 2) (v - (6 * n + 2)) (u - (6 * n + 2)) (j - (6 * n + 4)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 0)
  · by_cases H_1_0 : u < (0 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_2 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
    · by_cases H_1_1 : u < (3 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_2 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_3 : u < (6 * n + 1)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_4 : u < (6 * n + 2)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
  · by_cases H_0_1 : v < (3 * n + 1)
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_1 : u < (3 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_2 : u < (3 * n + 1)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_3 : u < (6 * n + 1)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_1_4 : u < (6 * n + 2)
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_1 : u < (3 * n + 0)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_2 : u < (3 * n + 1)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_3 : u < (6 * n + 1)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_1_4 : u < (6 * n + 2)
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 2)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_2_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 1))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 2))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 2))
    (_hc : u = (6 * n + 2) → j = 0)
    (_hd : v = (3 * n + 1) → u < (3 * n + 1) ∨ u = (3 * n + 1) ∧ j < (3 * n + 1) + 1)
    (htop : v < (1 * n + 1) ∨ v = (1 * n + 1) ∧ (u < (1 * n + 0) ∨ u = (1 * n + 0) ∧ j < (1 * n + 1))) :
    Budget (6 * n + 2) ((4 * n + 1) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 2) ((4 * n + 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 1)) (j - (6 * n + 4)) ∨
    Budget (6 * n + 2) ((4 * n + 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 2)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 2) ((4 * n + 1) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 2) ((4 * n + 1) + 1) (v - (3 * n + 1)) (u - (3 * n + 1)) (j - (3 * n + 2)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 1)
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_3_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 3))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 3))
    (_hc : u = (6 * n + 3) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) - 1 ∨ u = (3 * n + 2) - 1 ∧ j < (6 * n + 3) + 1 - (3 * n + 2)) :
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 4)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 2)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 1) (v - (3 * n + 2)) (u - (3 * n + 1)) (j - (3 * n + 2)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 1) (v - (3 * n + 2)) (u - (3 * n + 0)) (j - (9 * n + 6)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 1) (v - (3 * n + 1)) (u - (9 * n + 4)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 5)) (u - (0 * n + 0)) (j - (0 * n - 1)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 5)) (u - (0 * n - 1)) (j - (6 * n + 3)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 4)) (u - (6 * n + 3)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 3) ((4 * n + 1) + 2) (v - (6 * n + 4)) (u - (6 * n + 2)) (j - (6 * n + 4)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 1)
  · by_cases H_1_0 : u < (3 * n + 0)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_2 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_3 : j < (6 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
    · by_cases H_1_1 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_2 : u < (6 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_3 : u < (6 * n + 3)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
  · by_cases H_0_1 : v < (3 * n + 2)
    · by_cases H_1_0 : u < (3 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_2 : u < (6 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
    · by_cases H_1_0 : u < (3 * n + 0)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_2 : u < (6 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 2)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 2)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 3)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_3_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 3))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 3))
    (_hc : u = (6 * n + 3) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) - 1 ∨ u = (3 * n + 2) - 1 ∧ j < (6 * n + 3) + 1 - (3 * n + 2))
    (htop : v < (1 * n + 0) ∨ v = (1 * n + 0) ∧ (u < (1 * n + 1) ∨ u = (1 * n + 1) ∧ j < (5 * n + 3))) :
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 4)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 2)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 3) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (3 * n + 1)) (j - (3 * n + 2)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 2)
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 2)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 3)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 2)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 2)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 2)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 3)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 2)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_4_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 4))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 4))
    (_hc : u = (6 * n + 4) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) ∨ u = (3 * n + 2) ∧ j < (3 * n + 2) + 1) :
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (3 * n + 2)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (3 * n + 1)) (j - (9 * n + 8)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 1) (v - (3 * n + 1)) (u - (9 * n + 6)) (j - (3 * n + 4)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 5)) (u - (0 * n + 1)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 5)) (u - (0 * n + 0)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 4)) (u - (6 * n + 5)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 4) ((4 * n + 2) + 2) (v - (6 * n + 4)) (u - (6 * n + 4)) (j - (6 * n + 6)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 1)
  · by_cases H_1_0 : u < (0 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_2 : j < (3 * n + 4)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
    · by_cases H_1_1 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_2 : u < (3 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_3 : u < (6 * n + 3)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_4 : u < (6 * n + 4)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
  · by_cases H_0_1 : v < (3 * n + 2)
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_2 : u < (3 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_1_4 : u < (6 * n + 4)
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
    · by_cases H_1_0 : u < (0 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
      · by_cases H_1_1 : u < (3 * n + 1)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
        · by_cases H_1_2 : u < (3 * n + 2)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
          · by_cases H_1_3 : u < (6 * n + 3)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
            · by_cases H_1_4 : u < (6 * n + 4)
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
              · by_cases H_2_0 : j < (0 * n + 1)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_1 : j < (3 * n + 3)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_2 : j < (3 * n + 4)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_4_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 2))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 4))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 4))
    (_hc : u = (6 * n + 4) → j = 0)
    (_hd : v = (3 * n + 2) → u < (3 * n + 2) ∨ u = (3 * n + 2) ∧ j < (3 * n + 2) + 1)
    (htop : v < (1 * n + 0) ∨ v = (1 * n + 0) ∧ (u < (1 * n + 1) ∨ u = (1 * n + 1) ∧ j < (1 * n + 2))) :
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 3)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 4) ((4 * n + 3) + 1) (v - (3 * n + 2)) (u - (3 * n + 2)) (j - (3 * n + 3)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 2)
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 3)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 4)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 3)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 4)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega

set_option maxHeartbeats 9000000 in
theorem cover_5_0 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 3))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 5))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 5))
    (_hc : u = (6 * n + 5) → j = 0)
    (_hd : v = (3 * n + 3) → u < (3 * n + 3) - 1 ∨ u = (3 * n + 3) - 1 ∧ j < (6 * n + 5) + 1 - (3 * n + 3)) :
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (6 * n + 7)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n - 1)) (u - (6 * n + 5)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 1) (v - (3 * n + 3)) (u - (3 * n + 2)) (j - (3 * n + 3)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 1) (v - (3 * n + 3)) (u - (3 * n + 1)) (j - (9 * n + 9)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 1) (v - (3 * n + 2)) (u - (9 * n + 7)) (j - (3 * n + 4)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 7)) (u - (0 * n + 0)) (j - (0 * n - 1)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 7)) (u - (0 * n - 1)) (j - (6 * n + 5)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 6)) (u - (6 * n + 5)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 5) ((4 * n + 2) + 2) (v - (6 * n + 6)) (u - (6 * n + 4)) (j - (6 * n + 6)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 2)
  · by_cases H_1_0 : u < (3 * n + 1)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_2 : j < (3 * n + 4)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_3 : j < (6 * n + 5)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
    · by_cases H_1_1 : u < (3 * n + 2)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 5)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_2 : u < (6 * n + 4)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 5)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_3 : u < (6 * n + 5)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
  · by_cases H_0_1 : v < (3 * n + 3)
    · by_cases H_1_0 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 5)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_1 : u < (3 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 5)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_2 : u < (6 * n + 4)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_1_3 : u < (6 * n + 5)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
    · by_cases H_1_0 : u < (3 * n + 1)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_2 : j < (3 * n + 4)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_3 : j < (6 * n + 5)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
      · by_cases H_1_1 : u < (3 * n + 2)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_2 : j < (3 * n + 4)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_3 : j < (6 * n + 5)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
        · by_cases H_1_2 : u < (6 * n + 4)
          · by_cases H_2_0 : j < (0 * n + 1)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · by_cases H_2_1 : j < (3 * n + 3)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_2 : j < (3 * n + 4)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_3 : j < (6 * n + 5)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
          · by_cases H_1_3 : u < (6 * n + 5)
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
            · by_cases H_2_0 : j < (0 * n + 1)
              · simp (disch := omega) only [max_eq_left, max_eq_right]
                omega
              · by_cases H_2_1 : j < (3 * n + 3)
                · simp (disch := omega) only [max_eq_left, max_eq_right]
                  omega
                · by_cases H_2_2 : j < (3 * n + 4)
                  · simp (disch := omega) only [max_eq_left, max_eq_right]
                    omega
                  · by_cases H_2_3 : j < (6 * n + 5)
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega
                    · simp (disch := omega) only [max_eq_left, max_eq_right]
                      omega

set_option maxHeartbeats 9000000 in
theorem cover_5_1 (n v u j : ℤ)
    (hn : 1 ≤ n)
    (hv : 0 ≤ v ∧ v ≤ (3 * n + 3))
    (hu : 0 ≤ u ∧ u ≤ (6 * n + 5))
    (hj : 0 ≤ j ∧ j ≤ (6 * n + 5))
    (_hc : u = (6 * n + 5) → j = 0)
    (_hd : v = (3 * n + 3) → u < (3 * n + 3) - 1 ∨ u = (3 * n + 3) - 1 ∧ j < (6 * n + 5) + 1 - (3 * n + 3))
    (htop : v < (1 * n + 1) ∨ v = (1 * n + 1) ∧ (u < (1 * n + 1) ∨ u = (1 * n + 1) ∧ j < (5 * n + 5))) :
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n - 1)) (j - (6 * n + 6)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 4)) (j - (6 * n + 7)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n - 1)) (u - (6 * n + 5)) (j - (0 * n + 1)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 0) (v - (0 * n + 0)) (u - (0 * n + 0)) (j - (0 * n + 0)) ∨
    Budget (6 * n + 5) ((4 * n + 3) + 1) (v - (3 * n + 3)) (u - (3 * n + 2)) (j - (3 * n + 3)) := by
  unfold Budget
  by_cases H_0_0 : v < (3 * n + 3)
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 4)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 5)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
  · by_cases H_1_0 : u < (3 * n + 2)
    · by_cases H_2_0 : j < (0 * n + 1)
      · simp (disch := omega) only [max_eq_left, max_eq_right]
        omega
      · by_cases H_2_1 : j < (3 * n + 3)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
    · by_cases H_1_1 : u < (6 * n + 4)
      · by_cases H_2_0 : j < (0 * n + 1)
        · simp (disch := omega) only [max_eq_left, max_eq_right]
          omega
        · by_cases H_2_1 : j < (3 * n + 3)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
      · by_cases H_1_2 : u < (6 * n + 5)
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
        · by_cases H_2_0 : j < (0 * n + 1)
          · simp (disch := omega) only [max_eq_left, max_eq_right]
            omega
          · by_cases H_2_1 : j < (3 * n + 3)
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega
            · simp (disch := omega) only [max_eq_left, max_eq_right]
              omega

end A369818

namespace A369818

set_option maxHeartbeats 1500000 in
theorem upper_0 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+12
    let a := h+1
    let c := h*a+1
    let m := 3*n+6
    let e := m+1
    let d := m*c+m*a+e
    let x := (4 * n + 8)*d + (1 * n + 2)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 8)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 8) + (-1) ∨ w = (4 * n + 8) + (0) ∨ w = (4 * n + 8) + (1) ∨ w = (4 * n + 8) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 8)*a+(4 * n + 10) ∧ (4 * n + 8)*a+(4 * n + 10) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (-1))*d+(4 * n + 8)*c+((4 * n + 8)*a+(4 * n + 10)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 8)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 8)+0)*c+((4 * n + 8)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 8)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 9) ∧ (4 * n + 9) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 8)+1)*c+((-2 * n - 4)*a+(4 * n + 9)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 9) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 9)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (0))*d+(1 * n + 2)*c+((1 * n + 2)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 2)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 2)+0)*c+((1 * n + 2)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 2)+1)*c+((-5 * n - 10)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 10)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 7)*a+(4 * n + 10) ∧ (4 * n + 7)*a+(4 * n + 10) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (1))*d+(-2 * n - 5)*c+((4 * n + 7)*a+(4 * n + 10)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 5)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+0)*c+((4 * n + 7)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 7)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 9) ∧ (4 * n + 9) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+1)*c+((-2 * n - 5)*a+(4 * n + 9)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 9) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 9)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 1)*a+(1 * n + 3) ∧ (1 * n + 1)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (2))*d+(-5 * n - 11)*c+((1 * n + 1)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 11)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 11)+0)*c+((1 * n + 1)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 1)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 11)+1)*c+((-5 * n - 11)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_1 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+13
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := -m
    let d := m*c+m*a+e
    let x := (4 * n + 8)*d + (1 * n + 3)*c + (1 * n + 2)*a + (5 * n + 12)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 8)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 8) + (-1) ∨ w = (4 * n + 8) + (0) ∨ w = (4 * n + 8) + (1) ∨ w = (4 * n + 8) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 9)*a+(2 * n + 5) ∧ (4 * n + 9)*a+(2 * n + 5) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (-1))*d+(4 * n + 10)*c+((4 * n + 9)*a+(2 * n + 5)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 9)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 9)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 4) ∧ (2 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 4)*a+(2 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 2)*a+(5 * n + 12) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (0))*d+(1 * n + 3)*c+((1 * n + 2)*a+(5 * n + 12)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 3)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 3)+0)*c+((1 * n + 2)*a+(5 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 11) ∧ (5 * n + 11) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (0))*d+((1 * n + 3)+1)*c+((-5 * n - 11)*a+(5 * n + 11)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 11) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 11)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 9)*a+(2 * n + 6) ∧ (4 * n + 9)*a+(2 * n + 6) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (1))*d+(-2 * n - 5)*c+((4 * n + 9)*a+(2 * n + 6)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 5)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+0)*c+((4 * n + 9)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 9)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (1))*d+((-2 * n - 5)+1)*c+((-2 * n - 4)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 8) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(5 * n + 13) ∧ (1 * n + 2)*a+(5 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 8) + (2))*d+(-5 * n - 12)*c+((1 * n + 2)*a+(5 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 12)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 12)+0)*c+((1 * n + 2)*a+(5 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 8) + (2))*d+((-5 * n - 12)+1)*c+((-5 * n - 11)*a+(5 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_2 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+14
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := m+1
    let d := m*c+m*a+e
    let x := (4 * n + 9)*d + (1 * n + 3)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 9)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 9) + (-1) ∨ w = (4 * n + 9) + (0) ∨ w = (4 * n + 9) + (1) ∨ w = (4 * n + 9) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 9)*a+(4 * n + 11) ∧ (4 * n + 9)*a+(4 * n + 11) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (-1))*d+(4 * n + 10)*c+((4 * n + 9)*a+(4 * n + 11)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 11) ∧ (4 * n + 11) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 9)*a+(4 * n + 11)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 9)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 11) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 11)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 5)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (0))*d+(1 * n + 3)*c+((1 * n + 2)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 3)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (0))*d+((1 * n + 3)+0)*c+((1 * n + 2)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (0))*d+((1 * n + 3)+1)*c+((-5 * n - 12)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 8)*a+(4 * n + 11) ∧ (4 * n + 8)*a+(4 * n + 11) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (1))*d+(-2 * n - 5)*c+((4 * n + 8)*a+(4 * n + 11)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 5)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 11) ∧ (4 * n + 11) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (1))*d+((-2 * n - 5)+0)*c+((4 * n + 8)*a+(4 * n + 11)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 8)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 11) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 11)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 10) ∧ (4 * n + 10) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (1))*d+((-2 * n - 5)+1)*c+((-2 * n - 6)*a+(4 * n + 10)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 6)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 10) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 10)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 9) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 1)*a+(1 * n + 3) ∧ (1 * n + 1)*a+(1 * n + 3) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 9) + (2))*d+(-5 * n - 12)*c+((1 * n + 1)*a+(1 * n + 3)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 12)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (2))*d+((-5 * n - 12)+0)*c+((1 * n + 1)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 1)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 2) ∧ (1 * n + 2) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 9) + (2))*d+((-5 * n - 12)+1)*c+((-5 * n - 13)*a+(1 * n + 2)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 13)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 2) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 2)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_3 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+15
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := -m
    let d := m*c+m*a+e
    let x := (4 * n + 10)*d + (1 * n + 2)*c + (1 * n + 3)*a + (5 * n + 13)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 10)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 10) + (-1) ∨ w = (4 * n + 10) + (0) ∨ w = (4 * n + 10) + (1) ∨ w = (4 * n + 10) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 11)*a+(2 * n + 5) ∧ (4 * n + 11)*a+(2 * n + 5) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (-1))*d+(4 * n + 10)*c+((4 * n + 11)*a+(2 * n + 5)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 11)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 4) ∧ (2 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 4)*a+(2 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 3)*a+(5 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (0))*d+(1 * n + 2)*c+((1 * n + 3)*a+(5 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 2)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (0))*d+((1 * n + 2)+0)*c+((1 * n + 3)*a+(5 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (0))*d+((1 * n + 2)+1)*c+((-5 * n - 12)*a+(5 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 11)*a+(2 * n + 6) ∧ (4 * n + 11)*a+(2 * n + 6) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (1))*d+(-2 * n - 7)*c+((4 * n + 11)*a+(2 * n + 6)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 7)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (1))*d+((-2 * n - 7)+0)*c+((4 * n + 11)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (1))*d+((-2 * n - 7)+1)*c+((-2 * n - 4)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 4)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 10) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 14) ∧ (1 * n + 3)*a+(5 * n + 14) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 10) + (2))*d+(-5 * n - 15)*c+((1 * n + 3)*a+(5 * n + 14)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 15)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 14) ∧ (5 * n + 14) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (2))*d+((-5 * n - 15)+0)*c+((1 * n + 3)*a+(5 * n + 14)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 14) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 14)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 10) + (2))*d+((-5 * n - 15)+1)*c+((-5 * n - 12)*a+(5 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_4 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+16
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := m+1
    let d := m*c+m*a+e
    let x := (4 * n + 11)*d + (1 * n + 2)*c + (1 * n + 3)*a + (1 * n + 4)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 11)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 11) + (-1) ∨ w = (4 * n + 11) + (0) ∨ w = (4 * n + 11) + (1) ∨ w = (4 * n + 11) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 11)*a+(4 * n + 13) ∧ (4 * n + 11)*a+(4 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (-1))*d+(4 * n + 10)*c+((4 * n + 11)*a+(4 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 10)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 13) ∧ (4 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 10)+0)*c+((4 * n + 11)*a+(4 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 11)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 12) ∧ (4 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 10)+1)*c+((-2 * n - 5)*a+(4 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 3)*a+(1 * n + 4) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (0))*d+(1 * n + 2)*c+((1 * n + 3)*a+(1 * n + 4)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 2)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 4) ∧ (1 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 2)+0)*c+((1 * n + 3)*a+(1 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 2)+1)*c+((-5 * n - 13)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 13)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 10)*a+(4 * n + 13) ∧ (4 * n + 10)*a+(4 * n + 13) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (1))*d+(-2 * n - 7)*c+((4 * n + 10)*a+(4 * n + 13)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 7)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 13) ∧ (4 * n + 13) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+0)*c+((4 * n + 10)*a+(4 * n + 13)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 10)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 13) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 13)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (4 * n + 12) ∧ (4 * n + 12) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+1)*c+((-2 * n - 6)*a+(4 * n + 12)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 6)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (4 * n + 12) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (4 * n + 12)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 2)*a+(1 * n + 4) ∧ (1 * n + 2)*a+(1 * n + 4) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (2))*d+(-5 * n - 15)*c+((1 * n + 2)*a+(1 * n + 4)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 15)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 4) ∧ (1 * n + 4) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 15)+0)*c+((1 * n + 2)*a+(1 * n + 4)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 2)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 4) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 4)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 15)+1)*c+((-5 * n - 14)*a+(1 * n + 3)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 14)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (1 * n + 3) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (1 * n + 3)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

set_option maxHeartbeats 1500000 in
theorem upper_5 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+17
    let a := h+1
    let c := h*a+1
    let m := 3*n+9
    let e := -m
    let d := m*c+m*a+e
    let x := (4 * n + 11)*d + (1 * n + 3)*c + (1 * n + 3)*a + (5 * n + 15)
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro h a c m e d x s w v u j hs hb heq
  have ha : 1 ≤ a := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hc : a ≤ c := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hd : c ≤ d := by apply sub_nonneg.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hx : 0 ≤ x := by dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hshort : h*c < 2*d := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hlong : h*d < 2*x := by apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hsum := signed_tail_bound hb ha hc hd
  have hs_one : s = 1 := by
    by_contra! hne
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx
    omega
  subst s
  simp only [one_mul] at heq
  have hd0 : 0 < d := by omega
  unfold SignedBudget at hb
  have hwmax := le_max_right w 0
  have hwmmax := le_max_right (-w) 0
  have hvmax := le_max_right v 0
  have hvmmax := le_max_right (-v) 0
  have humax := le_max_right u 0
  have humm := le_max_right (-u) 0
  have hjmax := le_max_right j 0
  have hjmmax := le_max_right (-j) 0
  have hjbounds : -h ≤ j ∧ j ≤ h := by omega
  have huj : max u 0 + max j 0 ≤ h := by omega
  have hujm : max (-u) 0 + max (-j) 0 ≤ h := by omega
  have ht := tail_bounds v u j a c h ha hc (by omega) (by omega)
  have hrem : 0 ≤ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) < d := by
    constructor
    · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
  have hw := signed_high_coefficient (b := 2) (x := (4 * n + 11)) (w := w) (t := v*c+u*a+j) hd0 hrem
    (by omega)
    (by linear_combination heq)
  have hwcase : w = (4 * n + 11) + (-1) ∨ w = (4 * n + 11) + (0) ∨ w = (4 * n + 11) + (1) ∨ w = (4 * n + 11) + (2) := by omega
  rcases hwcase with hw | hw | hw | hw
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (-1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 12)*a+(2 * n + 6) ∧ (4 * n + 12)*a+(2 * n + 6) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (-1))*d+(4 * n + 12)*c+((4 * n + 12)*a+(2 * n + 6)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (4 * n + 12)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 12)+0)*c+((4 * n + 12)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 5) ∧ (2 * n + 5) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (-1))*d+((4 * n + 12)+1)*c+((-2 * n - 5)*a+(2 * n + 5)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 5) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 5)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (0)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*a+(5 * n + 15) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (0))*d+(1 * n + 3)*c+((1 * n + 3)*a+(5 * n + 15)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (1 * n + 3)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 15) ∧ (5 * n + 15) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 3)+0)*c+((1 * n + 3)*a+(5 * n + 15)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 15) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 15)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 14) ∧ (5 * n + 14) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (0))*d+((1 * n + 3)+1)*c+((-5 * n - 14)*a+(5 * n + 14)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 14)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 14) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 14)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (1)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (4 * n + 12)*a+(2 * n + 7) ∧ (4 * n + 12)*a+(2 * n + 7) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (1))*d+(-2 * n - 7)*c+((4 * n + 12)*a+(2 * n + 7)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-2 * n - 7)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 7) ∧ (2 * n + 7) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+0)*c+((4 * n + 12)*a+(2 * n + 7)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (4 * n + 12)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 7) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 7)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (2 * n + 6) ∧ (2 * n + 6) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (1))*d+((-2 * n - 7)+1)*c+((-2 * n - 5)*a+(2 * n + 6)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-2 * n - 5)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (2 * n + 6) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (2 * n + 6)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
  · rw [hw] at heq hb
    have hw0 : 0 ≤ ((4 * n + 11) + (2)) := by omega
    simp only [max_eq_left hw0, max_eq_right (neg_nonpos.mpr hw0), add_zero] at hb
    have hre : 0 ≤ (1 * n + 3)*a+(5 * n + 16) ∧ (1 * n + 3)*a+(5 * n + 16) < c := by
      constructor
      · dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
      · apply sub_pos.mp; dsimp [x, d, c, a, e, m, h]; ring_nf; positivity
    have hid : x = ((4 * n + 11) + (2))*d+(-5 * n - 16)*c+((1 * n + 3)*a+(5 * n + 16)) := by
      dsimp [x, d, c, a, e, m, h]; ring
    have hv := signed_second_coefficient (h := h) (v₀ := (-5 * n - 16)) (v := v) ha rfl hc hre huj hujm
      (by linear_combination heq - hid)
    rcases hv with hv | hv
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 16) ∧ (5 * n + 16) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 16)+0)*c+((1 * n + 3)*a+(5 * n + 16)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (1 * n + 3)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 16) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 16)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
    · rw [hv] at heq hb
      have hnum : 0 ≤ (5 * n + 15) ∧ (5 * n + 15) < a := by dsimp [a,h]; omega
      have hid' : x = ((4 * n + 11) + (2))*d+((-5 * n - 16)+1)*c+((-5 * n - 14)*a+(5 * n + 15)) := by
        dsimp [x, d, c, a, e, m, h]; ring
      have hu := signed_third_coefficient (h := h) (u₀ := (-5 * n - 14)) (u := u) (j := j) rfl
        (by dsimp [h]; omega) hnum hjbounds (by linear_combination heq - hid')
      rcases hu with hu | hu
      · have hj : j = (5 * n + 15) := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega
      · have hj : j = (5 * n + 15)-a := by rw [hu] at heq; linear_combination hid' - heq
        rw [hu, hj] at hb
        dsimp [a,h] at hb
        omega

end A369818

namespace A369818

private theorem witness_of_budget
    {h a c d m e q Q v u j delta eps zeta sv su sj : ℤ}
    (hc : c = h*a+1) (hd : d = m*c+m*a+e) (hq : q ≤ Q) (hw : 0 ≤ q+delta)
    (hV : sv = delta*m-eps) (hU : su = delta*m+eps*h-zeta)
    (hJ : sj = delta*e+eps+zeta*a)
    (hb : Budget h (Q+delta) (v-sv) (u-su) (j-sj)) :
    ∃ w V U J, SignedBudget h 1 w V U J ∧ q*d+v*c+u*a+j = w*d+V*c+U*a+J := by
  have hval : v-sv = v-delta*m+eps := by rw [hV]; ring
  have hmid : u-su = u-delta*m-eps*h+zeta := by rw [hU]; ring
  have hlast : j-sj = j-delta*e-eps-zeta*a := by rw [hJ]; ring
  unfold Budget at hb
  rw [hval, hmid, hlast] at hb
  exact signed_collision_from_offset hc hd hw (by linarith only [hb.1, hq]) hb.2

set_option maxHeartbeats 1200000 in
theorem interval_0 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+12
    let a := h+1
    let c := h*a+1
    let m := 3*n+6
    let e := m+1
    let d := m*c+m*a+e
    let x₀ := (4 * n + 8)*d + (1 * n + 2)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 8)*d + ((1 * n + 2)*c+(1 * n + 2)*a+(1 * n + 3)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+0 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+0 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have u_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have j_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have hcut : 0 ≤ m+1 ∧ m+1 < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m ∨ u = m ∧ j < m+1 := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 8)-1) := by omega
    have hb := cover_0_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 11)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 6)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 6)) (su := (3 * n + 5)) (sj := (9 * n + 20))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (0)) (sv := (3 * n + 5)) (su := (9 * n + 18)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (-1)) (sv := (6 * n + 13)) (su := (0 * n + 1)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (0)) (sv := (6 * n + 13)) (su := (0 * n + 0)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (-1)) (sv := (6 * n + 12)) (su := (6 * n + 13)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (0)) (sv := (6 * n + 12)) (su := (6 * n + 12)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 8) := by omega
    have hb := cover_0_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 11)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 6)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_1 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+13
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := -m
    let d := m*c+m*a+e
    let x₀ := (4 * n + 8)*d + (1 * n + 3)*c + (1 * n + 2)*a + (5 * n + 12)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (5 * n + 12) ∧ (5 * n + 12) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 2)*a+(5 * n + 12) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 8)*d + ((1 * n + 3)*c+(1 * n + 2)*a+(5 * n + 12)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+1 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+1 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have u_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have j_aff : (5 * (n+2) + 2) = (5 * n + 12) := by ring
  have hcut : 0 ≤ a-m ∧ a-m < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m-1 ∨ u = m-1 ∧ j < a-m := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m-1) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 8)-1) := by omega
    have hb := cover_1_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 7)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (2)) (sv := (3 * n + 7)) (su := (3 * n + 5)) (sj := (9 * n + 21))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (1)) (sv := (3 * n + 6)) (su := (9 * n + 19)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (1)) (sv := (6 * n + 15)) (su := (0 * n + 0)) (sj := (0 * n - 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (2)) (sv := (6 * n + 15)) (su := (0 * n - 1)) (sj := (6 * n + 13))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (1)) (sv := (6 * n + 14)) (su := (6 * n + 13)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 8)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (2)) (sv := (6 * n + 14)) (su := (6 * n + 12)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 8) := by omega
    have hb := cover_1_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 14))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 12)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 8)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 7)) (su := (3 * n + 6)) (sj := (3 * n + 7))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_2 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+14
    let a := h+1
    let c := h*a+1
    let m := 3*n+7
    let e := m+1
    let d := m*c+m*a+e
    let x₀ := (4 * n + 9)*d + (1 * n + 3)*c + (1 * n + 2)*a + (1 * n + 3)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (1 * n + 3) ∧ (1 * n + 3) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 2)*a+(1 * n + 3) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) ∧ (1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 9)*d + ((1 * n + 3)*c+(1 * n + 2)*a+(1 * n + 3)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+2 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+1 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have u_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have j_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have hcut : 0 ≤ m+1 ∧ m+1 < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m ∨ u = m ∧ j < m+1 := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 9)-1) := by omega
    have hb := cover_2_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 7)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 7)) (su := (3 * n + 6)) (sj := (9 * n + 23))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (0)) (sv := (3 * n + 6)) (su := (9 * n + 21)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (-1)) (sv := (6 * n + 15)) (su := (0 * n + 1)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (0)) (sv := (6 * n + 15)) (su := (0 * n + 0)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (-1)) (sv := (6 * n + 14)) (su := (6 * n + 15)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 9)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (0)) (sv := (6 * n + 14)) (su := (6 * n + 14)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 9) := by omega
    have hb := cover_2_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 13)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 9)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 7)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_3 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+15
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := -m
    let d := m*c+m*a+e
    let x₀ := (4 * n + 10)*d + (1 * n + 2)*c + (1 * n + 3)*a + (5 * n + 13)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (5 * n + 13) ∧ (5 * n + 13) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 3)*a+(5 * n + 13) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 10)*d + ((1 * n + 2)*c+(1 * n + 3)*a+(5 * n + 13)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+3 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+2 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have u_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have j_aff : (5 * (n+2) + 3) = (5 * n + 13) := by ring
  have hcut : 0 ≤ a-m ∧ a-m < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m-1 ∨ u = m-1 ∧ j < a-m := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m-1) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 10)-1) := by omega
    have hb := cover_3_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 8)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (2)) (sv := (3 * n + 8)) (su := (3 * n + 6)) (sj := (9 * n + 24))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (1)) (sv := (3 * n + 7)) (su := (9 * n + 22)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (1)) (sv := (6 * n + 17)) (su := (0 * n + 0)) (sj := (0 * n - 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (2)) (sv := (6 * n + 17)) (su := (0 * n - 1)) (sj := (6 * n + 15))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (1)) (sv := (6 * n + 16)) (su := (6 * n + 15)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 10)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (2)) (sv := (6 * n + 16)) (su := (6 * n + 14)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 10) := by omega
    have hb := cover_3_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 16))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 14)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 10)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 8)) (su := (3 * n + 7)) (sj := (3 * n + 8))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_4 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+16
    let a := h+1
    let c := h*a+1
    let m := 3*n+8
    let e := m+1
    let d := m*c+m*a+e
    let x₀ := (4 * n + 11)*d + (1 * n + 2)*c + (1 * n + 3)*a + (1 * n + 4)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (1 * n + 4) ∧ (1 * n + 4) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 3)*a+(1 * n + 4) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) ∧ (1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 11)*d + ((1 * n + 2)*c+(1 * n + 3)*a+(1 * n + 4)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+4 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+2 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 0) = (1 * n + 2) := by ring
  have u_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have j_aff : (1 * (n+2) + 2) = (1 * n + 4) := by ring
  have hcut : 0 ≤ m+1 ∧ m+1 < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m ∨ u = m ∧ j < m+1 := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 11)-1) := by omega
    have hb := cover_4_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 8)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 8)) (su := (3 * n + 7)) (sj := (9 * n + 26))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (0)) (sv := (3 * n + 7)) (su := (9 * n + 24)) (sj := (3 * n + 10))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (-1)) (sv := (6 * n + 17)) (su := (0 * n + 1)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (0)) (sv := (6 * n + 17)) (su := (0 * n + 0)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (-1)) (sv := (6 * n + 16)) (su := (6 * n + 17)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (0)) (sv := (6 * n + 16)) (su := (6 * n + 16)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 11) := by omega
    have hb := cover_4_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 15)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (0)) (sv := (3 * n + 8)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

set_option maxHeartbeats 1200000 in
theorem interval_5 (n : ℤ) (hn : 0 ≤ n) :
    let h := 6*n+17
    let a := h+1
    let c := h*a+1
    let m := 3*n+9
    let e := -m
    let d := m*c+m*a+e
    let x₀ := (4 * n + 11)*d + (1 * n + 3)*c + (1 * n + 3)*a + (5 * n + 15)
    ∀ x : ℤ, d < x → x < x₀ →
      ∃ w V U J, SignedBudget h 1 w V U J ∧ x = w*d+V*c+U*a+J := by
  intro h a c m e d x₀ x hsmall hlarge
  have ha : 0 < a := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hc : 0 < c := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hd : 0 < d := by dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hlast : m*a+e < c := by apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  obtain ⟨q, v, u, j, hq, hdecomp, ht⟩ := canonical_digits (by dsimp [h]; omega)
    (a := a) (c := c) (m := m) (e := e) rfl rfl rfl hlast hd hsmall.le
  rw [hdecomp]
  have hJ : 0 ≤ (5 * n + 15) ∧ (5 * n + 15) < a := by dsimp [a,h]; omega
  have hR : 0 ≤ (1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*a+(5 * n + 15) < c := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hQ : 0 ≤ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) ∧ (1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15) < d := by
    constructor
    · dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
    · apply sub_pos.mp; dsimp [x₀, d, c, a, e, m, h]; ring_nf; positivity
  have hstep : q*d + (v*c+u*a+j) < (4 * n + 11)*d + ((1 * n + 3)*c+(1 * n + 3)*a+(5 * n + 15)) := by
    calc
      _ = x := by linear_combination -hdecomp
      _ < x₀ := hlarge
      _ = _ := by dsimp [x₀]; ring
  have horder := (radix_lt_iff hd ht.tail_bound hQ).mp hstep
  have hj : 0 ≤ j ∧ j < a := by rcases ht.j_bounds with ⟨h₁,h₂⟩; dsimp [a]; omega
  have h_aff : 6*(n+2)+5 = h := by dsimp [h]; ring
  have m_aff : 3*(n+2)+3 = m := by dsimp [m]; ring
  have v_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have u_aff : (1 * (n+2) + 1) = (1 * n + 3) := by ring
  have j_aff : (5 * (n+2) + 5) = (5 * n + 15) := by ring
  have hcut : 0 ≤ a-m ∧ a-m < a := by dsimp [a,h,m]; omega
  have hboundary : v = m → u < m-1 ∨ u = m-1 ∧ j < a-m := by
    intro hv
    have hb := ht.final_row hv
    apply (radix_lt_iff (p := u) (q := m-1) ha hj hcut).mp
    convert hb using 1 <;> dsimp [e] <;> ring
  rcases horder with hlow | ⟨heq, htop⟩
  · have hbound : q ≤ ((4 * n + 11)-1) := by omega
    have hb := cover_5_0 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary)
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (6 * n + 19))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 17)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 9)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (2)) (sv := (3 * n + 9)) (su := (3 * n + 7)) (sj := (9 * n + 27))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (1)) (eps := (1)) (zeta := (1)) (sv := (3 * n + 8)) (su := (9 * n + 25)) (sj := (3 * n + 10))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (1)) (sv := (6 * n + 19)) (su := (0 * n + 0)) (sj := (0 * n - 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (-1)) (zeta := (2)) (sv := (6 * n + 19)) (su := (0 * n - 1)) (sj := (6 * n + 17))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (1)) (sv := (6 * n + 18)) (su := (6 * n + 17)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := ((4 * n + 11)-1)) (m := m) (e := e)
        (delta := (2)) (eps := (0)) (zeta := (2)) (sv := (6 * n + 18)) (su := (6 * n + 16)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
  · have hbound : q ≤ (4 * n + 11) := by omega
    have hb := cover_5_1 (n+2) v u j (by omega)
      (by rw [m_aff]; exact ht.v_bounds) (by rw [h_aff]; exact ht.u_bounds)
      (by rw [h_aff]; exact ht.j_bounds) (by rw [h_aff]; exact ht.last_zero)
      (by simp only [m_aff,h_aff]; exact hboundary) (by simp only [v_aff,u_aff,j_aff]; exact (canonical_tail_lt ha hc hj hJ ht.middle_bound hR).mp htop)
    rcases hb with hb | hb | hb | hb | hb
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (1)) (sv := (0 * n + 0)) (su := (0 * n - 1)) (sj := (6 * n + 18))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (1)) (sv := (0 * n - 1)) (su := (6 * n + 16)) (sj := (6 * n + 19))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (1)) (zeta := (0)) (sv := (0 * n - 1)) (su := (6 * n + 17)) (sj := (0 * n + 1))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (0)) (eps := (0)) (zeta := (0)) (sv := (0 * n + 0)) (su := (0 * n + 0)) (sj := (0 * n + 0))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring
    · apply witness_of_budget (Q := (4 * n + 11)) (m := m) (e := e)
        (delta := (1)) (eps := (0)) (zeta := (1)) (sv := (3 * n + 9)) (su := (3 * n + 8)) (sj := (3 * n + 9))
        rfl rfl hbound (by omega) (by dsimp [m]; ring) (by dsimp [m,h]; ring)
        (by dsimp [e,a,m,h]; ring)
      convert hb using 1 <;> ring

end A369818

namespace A369818

set_option maxHeartbeats 1200000 in
theorem fifth_0 (n : ℕ) :
    let h := 6*n+12
    let a := h+1
    let c := h*a+1
    let d := (3*n+6)*c+(3*n+6)*a+(3*n+7)
    let x := (4*n+8)*d+(1*n+2)*c+(1*n+2)*a+(1*n+3)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+6)-0 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+12 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+6)*(c : ℤ)+(3*(n : ℤ)+6)*(a : ℤ)+(3*(n : ℤ)+6+1) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+6)*(c : ℤ)+
      (3*(n : ℤ)+6-0)*(a : ℤ)+(3*(n : ℤ)+6+1-0) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+8)*(d : ℤ)+
      (1*(n : ℤ)+2)*(c : ℤ)+(1*(n : ℤ)+2)*(a : ℤ)+(1*(n : ℤ)+3) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+6) 0
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+6 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+8) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_0 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_0 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_1 (n : ℕ) :
    let h := 6*n+13
    let a := h+1
    let c := h*a+1
    let d := (3*n+7)*c+(3*n+6)*a+(3*n+7)
    let x := (4*n+8)*d+(1*n+3)*c+(1*n+2)*a+(5*n+12)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+7)-1 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+13 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+(3*(n : ℤ)+7)*(a : ℤ)+-(3*(n : ℤ)+7) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+
      (3*(n : ℤ)+7-1)*(a : ℤ)+(3*(n : ℤ)+7+1-1) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+8)*(d : ℤ)+
      (1*(n : ℤ)+3)*(c : ℤ)+(1*(n : ℤ)+2)*(a : ℤ)+(5*(n : ℤ)+12) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+7) 1
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+7 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+8) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_1 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_1 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_2 (n : ℕ) :
    let h := 6*n+14
    let a := h+1
    let c := h*a+1
    let d := (3*n+7)*c+(3*n+7)*a+(3*n+8)
    let x := (4*n+9)*d+(1*n+3)*c+(1*n+2)*a+(1*n+3)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+7)-0 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+14 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+(3*(n : ℤ)+7)*(a : ℤ)+(3*(n : ℤ)+7+1) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+
      (3*(n : ℤ)+7-0)*(a : ℤ)+(3*(n : ℤ)+7+1-0) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+9)*(d : ℤ)+
      (1*(n : ℤ)+3)*(c : ℤ)+(1*(n : ℤ)+2)*(a : ℤ)+(1*(n : ℤ)+3) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+7) 0
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+7 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+9) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_2 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_2 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_3 (n : ℕ) :
    let h := 6*n+15
    let a := h+1
    let c := h*a+1
    let d := (3*n+8)*c+(3*n+7)*a+(3*n+8)
    let x := (4*n+10)*d+(1*n+2)*c+(1*n+3)*a+(5*n+13)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+8)-1 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+15 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+(3*(n : ℤ)+8)*(a : ℤ)+-(3*(n : ℤ)+8) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+
      (3*(n : ℤ)+8-1)*(a : ℤ)+(3*(n : ℤ)+8+1-1) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+10)*(d : ℤ)+
      (1*(n : ℤ)+2)*(c : ℤ)+(1*(n : ℤ)+3)*(a : ℤ)+(5*(n : ℤ)+13) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+8) 1
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+8 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+10) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_3 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_3 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_4 (n : ℕ) :
    let h := 6*n+16
    let a := h+1
    let c := h*a+1
    let d := (3*n+8)*c+(3*n+8)*a+(3*n+9)
    let x := (4*n+11)*d+(1*n+2)*c+(1*n+3)*a+(1*n+4)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+8)-0 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+16 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+(3*(n : ℤ)+8)*(a : ℤ)+(3*(n : ℤ)+8+1) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+
      (3*(n : ℤ)+8-0)*(a : ℤ)+(3*(n : ℤ)+8+1-0) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+11)*(d : ℤ)+
      (1*(n : ℤ)+2)*(c : ℤ)+(1*(n : ℤ)+3)*(a : ℤ)+(1*(n : ℤ)+4) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+8) 0
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+8 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+11) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_4 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_4 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_5 (n : ℕ) :
    let h := 6*n+17
    let a := h+1
    let c := h*a+1
    let d := (3*n+9)*c+(3*n+8)*a+(3*n+9)
    let x := (4*n+11)*d+(1*n+3)*c+(1*n+3)*a+(5*n+15)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+9)-1 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+17 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+9)*(c : ℤ)+(3*(n : ℤ)+9)*(a : ℤ)+-(3*(n : ℤ)+9) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+9)*(c : ℤ)+
      (3*(n : ℤ)+9-1)*(a : ℤ)+(3*(n : ℤ)+9+1-1) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+11)*(d : ℤ)+
      (1*(n : ℤ)+3)*(c : ℤ)+(1*(n : ℤ)+3)*(a : ℤ)+(5*(n : ℤ)+15) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+9) 1
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+9 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+11) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_5 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_5 (n : ℤ) (by positivity)

end A369818

namespace A369818

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_1 : greedy 1 6 = [0,1,2,3,4,5] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 1 4 1 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 1) (A := 2) (C := 3) (D := 4) (X := 5)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 1) (a := 2) (c := 3) (d := 4) (x := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_2 : greedy 2 6 = [0,1,3,7,12,20] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 2 12 1 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 2) (A := 3) (C := 7) (D := 12) (X := 20)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 2) (a := 3) (c := 7) (d := 12) (x := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    exact checked_collision_block (lo := 13) (size := 7) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_3 : greedy 3 6 = [0,1,4,13,32,71] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 3 32 2 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 3) (A := 4) (C := 13) (D := 32) (X := 71)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 3) (a := 4) (c := 13) (d := 32) (x := 71)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    exact checked_collision_block (lo := 33) (size := 38) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_4 : greedy 4 6 = [0,1,5,21,55,153] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 4 55 2 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 4) (A := 5) (C := 21) (D := 55) (X := 153)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 4) (a := 5) (c := 21) (d := 55) (x := 153)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_56 : y < 152
    · exact checked_collision_block (lo := 56) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 152) (size := 1) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_5 : greedy 5 6 = [0,1,6,31,108,366] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 5 108 3 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 5) (A := 6) (C := 31) (D := 108) (X := 366)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 5) (a := 6) (c := 31) (d := 108) (x := 366)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_109 : y < 205
    · exact checked_collision_block (lo := 109) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_205 : y < 301
    · exact checked_collision_block (lo := 205) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 301) (size := 65) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_6 : greedy 6 6 = [0,1,7,43,154,668] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 6 154 3 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 6) (A := 7) (C := 43) (D := 154) (X := 668)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 6) (a := 7) (c := 43) (d := 154) (x := 668)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_155 : y < 251
    · exact checked_collision_block (lo := 155) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_251 : y < 347
    · exact checked_collision_block (lo := 251) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_347 : y < 443
    · exact checked_collision_block (lo := 347) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_443 : y < 539
    · exact checked_collision_block (lo := 443) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_539 : y < 635
    · exact checked_collision_block (lo := 539) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 635) (size := 33) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_7 : greedy 7 6 = [0,1,8,57,256,1153] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 7 256 4 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 7) (A := 8) (C := 57) (D := 256) (X := 1153)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 7) (a := 8) (c := 57) (d := 256) (x := 1153)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_257 : y < 353
    · exact checked_collision_block (lo := 257) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_353 : y < 449
    · exact checked_collision_block (lo := 353) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_449 : y < 545
    · exact checked_collision_block (lo := 449) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_545 : y < 641
    · exact checked_collision_block (lo := 545) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_641 : y < 737
    · exact checked_collision_block (lo := 641) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_737 : y < 833
    · exact checked_collision_block (lo := 737) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_833 : y < 929
    · exact checked_collision_block (lo := 833) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_929 : y < 1025
    · exact checked_collision_block (lo := 929) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1025 : y < 1121
    · exact checked_collision_block (lo := 1025) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 1121) (size := 32) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_8 : greedy 8 6 = [0,1,9,73,333,1822] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 8 333 4 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 8) (A := 9) (C := 73) (D := 333) (X := 1822)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 8) (a := 9) (c := 73) (d := 333) (x := 1822)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_334 : y < 430
    · exact checked_collision_block (lo := 334) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_430 : y < 526
    · exact checked_collision_block (lo := 430) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_526 : y < 622
    · exact checked_collision_block (lo := 526) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_622 : y < 718
    · exact checked_collision_block (lo := 622) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_718 : y < 814
    · exact checked_collision_block (lo := 718) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_814 : y < 910
    · exact checked_collision_block (lo := 814) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_910 : y < 1006
    · exact checked_collision_block (lo := 910) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1006 : y < 1102
    · exact checked_collision_block (lo := 1006) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1102 : y < 1198
    · exact checked_collision_block (lo := 1102) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1198 : y < 1294
    · exact checked_collision_block (lo := 1198) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1294 : y < 1390
    · exact checked_collision_block (lo := 1294) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1390 : y < 1486
    · exact checked_collision_block (lo := 1390) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1486 : y < 1582
    · exact checked_collision_block (lo := 1486) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1582 : y < 1678
    · exact checked_collision_block (lo := 1582) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1678 : y < 1774
    · exact checked_collision_block (lo := 1678) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 1774) (size := 48) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_9 : greedy 9 6 = [0,1,10,91,500,3119] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 9 500 5 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 9) (A := 10) (C := 91) (D := 500) (X := 3119)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 9) (a := 10) (c := 91) (d := 500) (x := 3119)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_501 : y < 597
    · exact checked_collision_block (lo := 501) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_597 : y < 693
    · exact checked_collision_block (lo := 597) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_693 : y < 789
    · exact checked_collision_block (lo := 693) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_789 : y < 885
    · exact checked_collision_block (lo := 789) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_885 : y < 981
    · exact checked_collision_block (lo := 885) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_981 : y < 1077
    · exact checked_collision_block (lo := 981) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1077 : y < 1173
    · exact checked_collision_block (lo := 1077) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1173 : y < 1269
    · exact checked_collision_block (lo := 1173) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1269 : y < 1365
    · exact checked_collision_block (lo := 1269) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1365 : y < 1461
    · exact checked_collision_block (lo := 1365) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1461 : y < 1557
    · exact checked_collision_block (lo := 1461) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1557 : y < 1653
    · exact checked_collision_block (lo := 1557) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1653 : y < 1749
    · exact checked_collision_block (lo := 1653) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1749 : y < 1845
    · exact checked_collision_block (lo := 1749) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1845 : y < 1941
    · exact checked_collision_block (lo := 1845) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1941 : y < 2037
    · exact checked_collision_block (lo := 1941) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2037 : y < 2133
    · exact checked_collision_block (lo := 2037) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2133 : y < 2229
    · exact checked_collision_block (lo := 2133) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2229 : y < 2325
    · exact checked_collision_block (lo := 2229) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2325 : y < 2421
    · exact checked_collision_block (lo := 2325) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2421 : y < 2517
    · exact checked_collision_block (lo := 2421) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2517 : y < 2613
    · exact checked_collision_block (lo := 2517) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2613 : y < 2709
    · exact checked_collision_block (lo := 2613) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2709 : y < 2805
    · exact checked_collision_block (lo := 2709) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2805 : y < 2901
    · exact checked_collision_block (lo := 2805) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2901 : y < 2997
    · exact checked_collision_block (lo := 2901) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2997 : y < 3093
    · exact checked_collision_block (lo := 2997) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 3093) (size := 26) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_10 : greedy 10 6 = [0,1,11,111,616,4448] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 10 616 5 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 10) (A := 11) (C := 111) (D := 616) (X := 4448)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 10) (a := 11) (c := 111) (d := 616) (x := 4448)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_617 : y < 713
    · exact checked_collision_block (lo := 617) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_713 : y < 809
    · exact checked_collision_block (lo := 713) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_809 : y < 905
    · exact checked_collision_block (lo := 809) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_905 : y < 1001
    · exact checked_collision_block (lo := 905) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1001 : y < 1097
    · exact checked_collision_block (lo := 1001) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1097 : y < 1193
    · exact checked_collision_block (lo := 1097) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1193 : y < 1289
    · exact checked_collision_block (lo := 1193) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1289 : y < 1385
    · exact checked_collision_block (lo := 1289) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1385 : y < 1481
    · exact checked_collision_block (lo := 1385) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1481 : y < 1577
    · exact checked_collision_block (lo := 1481) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1577 : y < 1673
    · exact checked_collision_block (lo := 1577) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1673 : y < 1769
    · exact checked_collision_block (lo := 1673) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1769 : y < 1865
    · exact checked_collision_block (lo := 1769) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1865 : y < 1961
    · exact checked_collision_block (lo := 1865) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1961 : y < 2057
    · exact checked_collision_block (lo := 1961) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2057 : y < 2153
    · exact checked_collision_block (lo := 2057) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2153 : y < 2249
    · exact checked_collision_block (lo := 2153) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2249 : y < 2345
    · exact checked_collision_block (lo := 2249) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2345 : y < 2441
    · exact checked_collision_block (lo := 2345) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2441 : y < 2537
    · exact checked_collision_block (lo := 2441) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2537 : y < 2633
    · exact checked_collision_block (lo := 2537) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2633 : y < 2729
    · exact checked_collision_block (lo := 2633) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2729 : y < 2825
    · exact checked_collision_block (lo := 2729) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2825 : y < 2921
    · exact checked_collision_block (lo := 2825) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2921 : y < 3017
    · exact checked_collision_block (lo := 2921) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3017 : y < 3113
    · exact checked_collision_block (lo := 3017) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3113 : y < 3209
    · exact checked_collision_block (lo := 3113) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3209 : y < 3305
    · exact checked_collision_block (lo := 3209) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3305 : y < 3401
    · exact checked_collision_block (lo := 3305) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3401 : y < 3497
    · exact checked_collision_block (lo := 3401) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3497 : y < 3593
    · exact checked_collision_block (lo := 3497) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3593 : y < 3689
    · exact checked_collision_block (lo := 3593) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3689 : y < 3785
    · exact checked_collision_block (lo := 3689) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3785 : y < 3881
    · exact checked_collision_block (lo := 3785) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3881 : y < 3977
    · exact checked_collision_block (lo := 3881) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3977 : y < 4073
    · exact checked_collision_block (lo := 3977) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4073 : y < 4169
    · exact checked_collision_block (lo := 4073) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4169 : y < 4265
    · exact checked_collision_block (lo := 4169) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4265 : y < 4361
    · exact checked_collision_block (lo := 4265) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 4361) (size := 87) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_11 : greedy 11 6 = [0,1,12,133,864,6348] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 11 864 6 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 11) (A := 12) (C := 133) (D := 864) (X := 6348)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 11) (a := 12) (c := 133) (d := 864) (x := 6348)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_865 : y < 961
    · exact checked_collision_block (lo := 865) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_961 : y < 1057
    · exact checked_collision_block (lo := 961) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1057 : y < 1153
    · exact checked_collision_block (lo := 1057) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1153 : y < 1249
    · exact checked_collision_block (lo := 1153) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1249 : y < 1345
    · exact checked_collision_block (lo := 1249) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1345 : y < 1441
    · exact checked_collision_block (lo := 1345) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1441 : y < 1537
    · exact checked_collision_block (lo := 1441) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1537 : y < 1633
    · exact checked_collision_block (lo := 1537) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1633 : y < 1729
    · exact checked_collision_block (lo := 1633) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1729 : y < 1825
    · exact checked_collision_block (lo := 1729) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1825 : y < 1921
    · exact checked_collision_block (lo := 1825) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1921 : y < 2017
    · exact checked_collision_block (lo := 1921) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2017 : y < 2113
    · exact checked_collision_block (lo := 2017) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2113 : y < 2209
    · exact checked_collision_block (lo := 2113) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2209 : y < 2305
    · exact checked_collision_block (lo := 2209) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2305 : y < 2401
    · exact checked_collision_block (lo := 2305) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2401 : y < 2497
    · exact checked_collision_block (lo := 2401) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2497 : y < 2593
    · exact checked_collision_block (lo := 2497) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2593 : y < 2689
    · exact checked_collision_block (lo := 2593) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2689 : y < 2785
    · exact checked_collision_block (lo := 2689) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2785 : y < 2881
    · exact checked_collision_block (lo := 2785) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2881 : y < 2977
    · exact checked_collision_block (lo := 2881) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2977 : y < 3073
    · exact checked_collision_block (lo := 2977) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3073 : y < 3169
    · exact checked_collision_block (lo := 3073) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3169 : y < 3265
    · exact checked_collision_block (lo := 3169) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3265 : y < 3361
    · exact checked_collision_block (lo := 3265) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3361 : y < 3457
    · exact checked_collision_block (lo := 3361) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3457 : y < 3553
    · exact checked_collision_block (lo := 3457) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3553 : y < 3649
    · exact checked_collision_block (lo := 3553) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3649 : y < 3745
    · exact checked_collision_block (lo := 3649) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3745 : y < 3841
    · exact checked_collision_block (lo := 3745) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3841 : y < 3937
    · exact checked_collision_block (lo := 3841) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3937 : y < 4033
    · exact checked_collision_block (lo := 3937) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4033 : y < 4129
    · exact checked_collision_block (lo := 4033) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4129 : y < 4225
    · exact checked_collision_block (lo := 4129) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4225 : y < 4321
    · exact checked_collision_block (lo := 4225) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4321 : y < 4417
    · exact checked_collision_block (lo := 4321) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4417 : y < 4513
    · exact checked_collision_block (lo := 4417) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4513 : y < 4609
    · exact checked_collision_block (lo := 4513) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4609 : y < 4705
    · exact checked_collision_block (lo := 4609) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4705 : y < 4801
    · exact checked_collision_block (lo := 4705) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4801 : y < 4897
    · exact checked_collision_block (lo := 4801) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4897 : y < 4993
    · exact checked_collision_block (lo := 4897) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4993 : y < 5089
    · exact checked_collision_block (lo := 4993) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5089 : y < 5185
    · exact checked_collision_block (lo := 5089) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5185 : y < 5281
    · exact checked_collision_block (lo := 5185) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5281 : y < 5377
    · exact checked_collision_block (lo := 5281) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5377 : y < 5473
    · exact checked_collision_block (lo := 5377) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5473 : y < 5569
    · exact checked_collision_block (lo := 5473) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5569 : y < 5665
    · exact checked_collision_block (lo := 5569) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5665 : y < 5761
    · exact checked_collision_block (lo := 5665) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5761 : y < 5857
    · exact checked_collision_block (lo := 5761) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5857 : y < 5953
    · exact checked_collision_block (lo := 5857) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5953 : y < 6049
    · exact checked_collision_block (lo := 5953) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_6049 : y < 6145
    · exact checked_collision_block (lo := 6049) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_6145 : y < 6241
    · exact checked_collision_block (lo := 6145) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_6241 : y < 6337
    · exact checked_collision_block (lo := 6241) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 6337) (size := 11) (by decide +kernel) (by omega) (by omega)

end A369818

namespace A369818

/-- The sequence starts at one. Index 5 of the greedy list is the fifth positive term. -/
noncomputable def fifthPositive (h : ℕ) : ℕ := (greedy h 6).getD 5 0

open Polynomial

private noncomputable def quartic (b c d e : ℚ) : Polynomial ℚ :=
  C 432 * X^4 + C b * X^3 + C c * X^2 + C d * X + C e

private theorem quartic_degree (b c d e : ℚ) : (quartic b c d e).natDegree = 4 := by
  unfold quartic
  compute_degree!

private theorem quartic_leadingCoeff (b c d e : ℚ) :
    (quartic b c d e).leadingCoeff = 432 := by
  rw [Polynomial.leadingCoeff, quartic_degree]
  norm_num [quartic, coeff_add, coeff_C_mul, coeff_X_pow]

/-- The precise universally quantified statement from the catalog proposal. -/
theorem main : ∀ i ∈ ({1,2,3,5,6,10} : Finset ℕ),
    ∃ P : Polynomial ℚ, P.natDegree = 4 ∧ P.leadingCoeff = 432 ∧
      ∀ n : ℕ, (fifthPositive (6*n+i) : ℚ) = P.eval (n : ℚ) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨quartic 468 204 44 5, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+1 = 6*k+13 := by omega
      rw [hk, hh, fifthPositive, fifth_1]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_1, small_7]
  · refine ⟨quartic 720 492 158 20, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+2 = 6*k+14 := by omega
      rw [hk, hh, fifthPositive, fifth_2]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_2, small_8]
  · refine ⟨quartic 1116 1056 444 71, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+3 = 6*k+15 := by omega
      rw [hk, hh, fifthPositive, fifth_3]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_3, small_9]
  · refine ⟨quartic 1656 2376 1518 366, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · let k := n-2
      have hk : n = k+2 := by dsimp [k]; omega
      have hh : 6*(k+2)+5 = 6*k+17 := by omega
      rw [hk, hh, fifthPositive, fifth_5]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_5, small_11]
  · refine ⟨quartic 1908 3180 2371 668, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 1 ≤ n
    · let k := n-1
      have hk : n = k+1 := by dsimp [k]; omega
      have hh : 6*(k+1)+6 = 6*k+12 := by omega
      rw [hk, hh, fifthPositive, fifth_0]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_6]
  · refine ⟨quartic 3096 8316 9928 4448, quartic_degree .., quartic_leadingCoeff .., ?_⟩
    intro n
    by_cases hn : 1 ≤ n
    · let k := n-1
      have hk : n = k+1 := by dsimp [k]; omega
      have hh : 6*(k+1)+10 = 6*k+16 := by omega
      rw [hk, hh, fifthPositive, fifth_4]
      simp [quartic]
      push_cast
      ring
    · interval_cases n <;> norm_num [fifthPositive, quartic, small_10]

/-- The numerator in O'Bryant's published Conjecture 9. -/
def sourceNumerator (h : ℕ) : ℕ :=
  if h = 4 then 918 else
  2*h^4 + match h % 6 with
  | 0 => 5*h^3+8*h^2+7*h+6
  | 1 => 5*h^3+7*h^2+7*h+9
  | 2 => 4*h^3+10*h^2+6*h+4
  | 3 => 7*h^3+5*h^2+9*h+3
  | 4 => 6*h^3+6*h^2+8*h+8
  | _ => 6*h^3+6*h^2+8*h+6

/-- The exact six quasi-polynomials and their exceptional value, for every positive index. -/
theorem source_formula (h : ℕ) (hh : 1 ≤ h) :
    6*fifthPositive h = sourceNumerator h := by
  by_cases he : h < 12
  · interval_cases h <;> norm_num [fifthPositive, sourceNumerator,
      small_1,small_2,small_3,small_4,small_5,small_6,small_7,small_8,small_9,small_10,small_11]
  · let k := h/6-2
    have hsplit : h = 6*k+12+(h%6) := by dsimp [k]; omega
    have hcases : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega
    rcases hcases with hr | hr | hr | hr | hr | hr
    · have hk : h = 6*k+12 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_0]
      simp
      ring
    · have hk : h = 6*k+13 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_1]
      simp
      ring
    · have hk : h = 6*k+14 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_2]
      simp
      ring
    · have hk : h = 6*k+15 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_3]
      simp
      ring
    · have hk : h = 6*k+16 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_4]
      simp
      ring
    · have hk : h = 6*k+17 := by omega
      have hne : h ≠ 4 := by omega
      simp only [sourceNumerator, if_neg hne, hr]
      rw [hk, fifthPositive, fifth_5]
      simp
      ring


/-- The exceptional h=4 term, outside the quartic progression starting at h=10. -/
theorem exceptional_four : fifthPositive 4 = 153 := by
  norm_num [fifthPositive, small_4]

end A369818

theorem OMA.solution : type_of% @OMA.S_oeis_a369818.main := A369818.main
