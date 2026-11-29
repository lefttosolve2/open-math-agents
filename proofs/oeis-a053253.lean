import OMAStatements.S_oeis_a053253

/-!
# Odd rows and columns in the coefficients of Ramanujan’s omega

John M. Campbell conjectured this interpretation, restated by Gus Wiseman.
Shishuo Fu and Dazhao Tang prove the corresponding generating function in
Theorem 3.5, equation (3.6), of Partitions with parts separated by parity.
The proof below groups diagrams by their largest row, then identifies the
resulting generating function with the defining expansion of omega.
-/

/- Restricted partitions and their formal power series. -/
namespace Campbell

open PowerSeries

abbrev Small (n k : ℕ) := ↥(Nat.Partition.restricted n (fun i => Odd i ∧ i ≤ 2*k+1))

noncomputable def block (s len : ℕ) : ℚ⟦X⟧ :=
  ∏ j ∈ Finset.range len, (1 - (X : ℚ⟦X⟧)^(s+2*j))⁻¹

noncomputable def family (r s : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n+1),
    PowerSeries.coeff n (X^(r*k) * block s (k+1)))

end Campbell

/- Remove one largest row and halve every remaining multiplicity. -/
namespace Campbell

open Multiset OMA.S_oeis_a053253

private def height (s : Multiset ℕ) (c : ℕ) : ℕ :=
  (s.filter (fun j => c < j)).card

private theorem height_step (s : Multiset ℕ) (j : ℕ) :
    height s j = height s (j+1) + s.count (j+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [height]
  | cons a s ih =>
    rcases lt_trichotomy a (j+1) with h | rfl | h
    · have h₁ : ¬ j < a := by omega
      have h₂ : ¬ j + 1 < a := by omega
      simpa [height, h₁, h₂, Multiset.count_cons, ne_of_gt h] using ih
    · simp [height] at ih ⊢
      omega
    · have h₁ : j < a := by omega
      simp [height, h₁, h, ne_of_lt h] at ih ⊢
      omega

private noncomputable def halfParts (s : Multiset ℕ) : Multiset ℕ :=
  (Finsupp.mapRange (fun c : ℕ => c/2) (by decide) s.toFinsupp).toMultiset

private theorem count_half (s : Multiset ℕ) (j : ℕ) :
    (halfParts s).count j = s.count j / 2 := by
  simp [halfParts, Finsupp.count_toMultiset, Multiset.toFinsupp_apply]

private theorem small_parts {n k : ℕ} (ν : Small n k) :
    ∀ j ∈ ν.val.parts, Odd j ∧ j ≤ 2*k+1 := by
  simpa [Nat.Partition.restricted] using ν.property

private def joinParts (n : ℕ) (v : Σ k : Fin (n+1), Small (n-k.val) k.val) :
    {μ : Nat.Partition (2*n+1) // OddRowsCols μ} := by
  rcases v with ⟨k,ν⟩
  let t := ν.val.parts
  have ht : ∀ j ∈ t, Odd j ∧ j ≤ 2*k.val+1 := small_parts ν
  let μ : Nat.Partition (2*n+1) := {
    parts := (2*k.val+1) ::ₘ (t+t)
    parts_pos := by
      intro j hj
      rcases Multiset.mem_cons.mp hj with rfl | hj
      · omega
      · exact ν.val.parts_pos ((Multiset.mem_add.mp hj).elim id id)
    parts_sum := by
      have hs : t.sum = n-k.val := ν.val.parts_sum
      simp only [Multiset.sum_cons, Multiset.sum_add]
      omega }
  refine ⟨μ, ?_, ?_⟩
  · intro j hj
    rcases Multiset.mem_cons.mp hj with rfl | hj
    · exact ⟨k.val, rfl⟩
    · exact (ht j ((Multiset.mem_add.mp hj).elim id id)).1
  · intro c hc
    change (( (2*k.val+1) ::ₘ (t+t)).filter (fun j => c < j)).card ≠ 0 at hc
    change Odd ((( (2*k.val+1) ::ₘ (t+t)).filter (fun j => c < j)).card)
    by_cases hc' : c < 2*k.val+1
    · simp [hc', Multiset.filter_add]
    · have hempty : t.filter (fun j => c < j) = 0 := Multiset.filter_eq_nil.mpr
          (fun j hj => by have := (ht j hj).2; omega)
      simp [hc', Multiset.filter_add, hempty] at hc

private theorem join_injective (n : ℕ) : Function.Injective (joinParts n) := by
  rintro ⟨k,u⟩ ⟨l,v⟩ h
  have hm := congrArg (fun w => w.val.parts) h
  change (2*k.val+1) ::ₘ (u.val.parts+u.val.parts) =
      (2*l.val+1) ::ₘ (v.val.parts+v.val.parts) at hm
  have hkl : k = l := by
    by_contra hne
    have hsize : 2*k.val+1 ≠ 2*l.val+1 := by
      intro eq
      apply hne
      apply Fin.ext
      omega
    have hc := congrArg (Multiset.count (2*k.val+1)) hm
    change Multiset.count _ _ = Multiset.count _ _ at hc
    rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hsize, Multiset.count_add,
      Multiset.count_add] at hc
    omega
  subst l
  congr 1
  apply Subtype.ext
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro j
  have hc := congrArg (Multiset.count j) ((Multiset.cons_inj_right _).mp hm)
  simp at hc
  omega

private theorem join_surjective (n : ℕ) : Function.Surjective (joinParts n) := by
  rintro ⟨μ, hμ⟩
  classical
  let s := μ.parts
  have hs : s ≠ 0 := by
    intro hz
    have := μ.parts_sum
    change s.sum = 2*n+1 at this
    simp [hz] at this
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hs
  have hne : s.toFinset.Nonempty := ⟨a, by simpa using ha⟩
  let P := s.toFinset.max' hne
  have hP : P ∈ s := by simpa [P] using s.toFinset.max'_mem hne
  have hmax (j) (hj : j ∈ s) : j ≤ P := s.toFinset.le_max' j (by simpa using hj)
  have hpos : 0 < P := μ.parts_pos hP
  obtain ⟨k,hk⟩ := hμ.1 P hP
  have hn : k < n+1 := by have := μ.le_of_mem_parts hP; omega
  let m : Fin (n+1) := ⟨k,hn⟩
  let t := halfParts s
  have hheight (c : ℕ) (hc : c < P) : Odd (height s c) := by
    apply hμ.2 c
    exact Nat.ne_of_gt (Multiset.card_pos_iff_exists_mem.mpr
      ⟨P, Multiset.mem_filter.mpr ⟨hP,hc⟩⟩)
  have htop : height s P = 0 := by
    simp [height, Multiset.filter_eq_nil.mpr (fun j hj => not_lt.mpr (hmax j hj))]
  have hrec : s = P ::ₘ (t+t) := by
    apply Multiset.ext.mpr
    intro j
    have hcount : t.count j = s.count j/2 := count_half _ _
    simp only [Multiset.count_cons, Multiset.count_add, hcount]
    by_cases hmem : j ∈ s
    · have hj : 0 < j := μ.parts_pos hmem
      have hle := hmax j hmem
      have hnext := height_step s (j-1)
      rw [show j-1+1=j by omega] at hnext
      obtain ⟨v,hv⟩ := hheight (j-1) (by omega)
      by_cases htj : j = P
      · subst j
        rw [htop, zero_add] at hnext
        simp only [ite_true]
        omega
      · obtain ⟨w,hw⟩ := hheight j (by omega)
        simp only [if_neg htj]
        omega
    · have hzero := Multiset.count_eq_zero_of_notMem hmem
      have hjp : j ≠ P := by rintro rfl; exact hmem hP
      simp [hzero, hjp]
  have hsub (j : ℕ) (hj : j ∈ t) : j ∈ s := by
    rw [hrec]
    simp [hj]
  let ν : Nat.Partition (n-m.val) := {
    parts := t
    parts_pos := fun hj => μ.parts_pos (hsub _ hj)
    parts_sum := by
      have hsum : s.sum = 2*n+1 := μ.parts_sum
      rw [hrec, Multiset.sum_cons, Multiset.sum_add] at hsum
      change t.sum = n-k
      omega }
  have hv : ν ∈ Nat.Partition.restricted (n-m.val) (fun i => Odd i ∧ i ≤ 2*m.val+1) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    exact ⟨hμ.1 _ (hsub _ hj), by have := hmax _ (hsub _ hj); change j ≤ 2*k+1; omega⟩
  refine ⟨⟨m,ν,hv⟩, Subtype.ext (Nat.Partition.ext ?_)⟩
  change (2*k+1) ::ₘ (t+t) = s
  rw [← hk, ← hrec]

noncomputable def partsEquiv (n : ℕ) :
    {μ : Nat.Partition (2*n+1) // OddRowsCols μ} ≃
      (Σ k : Fin (n+1), Small (n-k.val) k.val) :=
  (Equiv.ofBijective (joinParts n) ⟨join_injective n, join_surjective n⟩).symm

end Campbell

/- The coefficient of each finite product counts the smaller partition. -/
namespace Campbell

open PowerSeries PowerSeries.WithPiTopology

private theorem geometric_factor (i : ℕ) :
    (∑' j : ℕ, (X : ℚ⟦X⟧)^((i+1)*j)) = (1-X^(i+1))⁻¹ := by
  simp_rw [pow_mul]
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

theorem coeff_block (k m : ℕ) : coeff m (block 1 (k+1)) = (Nat.card (Small m k) : ℚ) := by
  let P := fun i : ℕ => Odd i ∧ i ≤ 2*k+1
  have h := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℚ P
  let f : ℕ → ℚ⟦X⟧ := fun i =>
    if P (i+1) then ∑' j : ℕ, X^((i+1)*j) else 1
  let I := (Finset.range (k+1)).image (fun j => 2*j)
  have hf : ∀ i ∉ I, f i = 1 := by
    intro i hi
    have hnot : ¬ P (i+1) := by
      rintro ⟨⟨j, hj⟩, hle⟩
      apply hi
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
    simp only [f, if_neg hnot]
  have hh : (∏' i, f i) = block 1 (k+1) := by
    rw [tprod_eq_prod hf]
    dsimp [I]
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro j hj
      have hmem := Finset.mem_range.mp hj
      have hjp : P (2*j+1) := ⟨⟨j, by omega⟩, by omega⟩
      simp only [f, if_pos hjp, geometric_factor]
      rw [Nat.add_comm 1 (2*j)]
    · intro a _ b _ hab
      change 2*a=2*b at hab
      omega
  change PowerSeries.mk _ = ∏' i, f i at h
  rw [← hh, ← h, coeff_mk]
  rw [Nat.card_eq_finsetCard]

theorem coeff_count (n : ℕ) :
    coeff n (family 1 1) = (Nat.card (Σ k : Fin (n+1), Small (n-k.val) k.val) : ℚ) := by
  rw [Nat.card_sigma, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => (Nat.card (Small (n-k) k) : ℚ)) (n+1)]
  simp only [family, coeff_mk, one_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := by simpa using Finset.mem_range.mp hk
  rw [coeff_X_pow_mul', if_pos hle, coeff_block]

end Campbell

/- Two changes of index give a recurrence for the diagonal series. -/
namespace Campbell

open PowerSeries

private noncomputable def cap (r s N : ℕ) : ℚ⟦X⟧ :=
  ∑ k ∈ Finset.range N, X^(r*k) * block s (k+1)

private theorem cap_succ (r s N : ℕ) :
    cap r s (N+1) = cap r s N + X^(r*N) * block s (N+1) := by
  unfold cap
  rw [Finset.sum_range_succ]

private theorem cancel_factor {s : ℕ} (hs : 0 < s) :
    (1 - (X : ℚ⟦X⟧)^s) * (1-X^s)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [Nat.ne_of_gt hs]

private theorem block_front (s N : ℕ) (hs : 0 < s) :
    (1-X^s) * block s (N+1) = block (s+2) N := by
  have shift (j : ℕ) : s+2*(j+1) = s+2+2*j := by omega
  have hf : block s (N+1) = block (s+2) N * (1-X^s)⁻¹ := by
    unfold block
    rw [Finset.prod_range_succ']
    simp only [shift, Nat.mul_zero, Nat.add_zero]
  rw [hf, mul_left_comm, cancel_factor hs, mul_one]

private theorem block_back (s N : ℕ) (hs : 0 < s) :
    (1-X^(s+2*N)) * block s (N+1) = block s N := by
  have hf : block s (N+1) = block s N * (1-X^(s+2*N))⁻¹ := by
    unfold block
    rw [Finset.prod_range_succ]
  rw [hf, mul_left_comm, cancel_factor (by omega), mul_one]

private theorem cap_front (r s N : ℕ) (hs : 0 < s) :
    (1-X^s) * cap r s (N+1) = 1 + X^r * cap r (s+2) N := by
  induction N with
  | zero => simpa [cap, block] using cancel_factor hs
  | succ N ih =>
    rw [cap_succ r s (N+1), cap_succ r (s+2) N, mul_add, ih, Nat.mul_succ, pow_add]
    linear_combination (X^(r*N) * X^r) * block_front s (N+1) hs

private theorem cap_back (r s N : ℕ) (hs : 0 < s) :
    (1-X^r) * cap r s N + X^(r*N)*block s N = 1+X^s*cap (r+2) s N := by
  induction N with
  | zero => simp [cap, block]
  | succ N ih =>
    rw [cap_succ r s N, cap_succ (r+2) s N, Nat.mul_succ, pow_add, Nat.add_mul, pow_add]
    have hb := block_back s N hs
    rw [pow_add] at hb
    linear_combination ih + (X^(r*N)) * hb

private theorem coeff_cap {r : ℕ} (hr : 0 < r) (s n N : ℕ) (hn : n < N) :
    coeff n (family r s) = coeff n (cap r s N) := by
  simp only [family, coeff_mk, cap, map_sum]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hn))
  intro i hi hsmall
  have hlo : n < i := by simpa using hsmall
  have hpos := Nat.le_mul_of_pos_left i hr
  rw [coeff_X_pow_mul', if_neg (by omega)]

private theorem coeff_mul_cap (u : ℚ⟦X⟧) {r : ℕ} (hr : 0 < r) (s n N : ℕ) (hn : n < N) :
    coeff n (u * family r s) = coeff n (u * cap r s N) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_cap hr s ij.2 N (by omega)]

private theorem family_front (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (1-X^s) * family r s = 1 + X^r * family r (s+2) := by
  ext n
  rw [coeff_mul_cap _ hr s n (n+2) (by omega), cap_front r s (n+1) hs, map_add, map_add,
    coeff_mul_cap _ hr (s+2) n (n+1) (by omega)]

private theorem family_back (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (1-X^r) * family r s = 1 + X^s * family (r+2) s := by
  ext n
  have h := congrArg (coeff n) (cap_back r s (n+1) hs)
  have hpos := Nat.le_mul_of_pos_left (n+1) hr
  have hz : coeff n (X^(r*(n+1))*block s (n+1)) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  rw [map_add, hz, add_zero, map_add] at h
  rw [coeff_mul_cap _ hr s n (n+1) (by omega), map_add,
    coeff_mul_cap _ (by omega : 0 < r+2) s n (n+1) (by omega)]
  exact h

theorem diagonal (i : ℕ) :
    (1-(X : ℚ⟦X⟧)^(2*i+1))^2 * family (2*i+1) (2*i+1) =
      1+X^(4*i+4) * family (2*(i+1)+1) (2*(i+1)+1) := by
  let r := 2*i+1
  have hr : 0 < r := by dsimp [r]; omega
  have hshift : 2*(i+1)+1 = r+2 := by dsimp [r]; omega
  have hexp : 4*i+4 = r+(r+2) := by dsimp [r]; omega
  change (1-X^r)^2*family r r = _
  rw [hshift, hexp, pow_add]
  linear_combination (1-X^r) * family_front r r hr hr +
    X^r * family_back r (r+2) hr (by omega)

end Campbell

/- Iteration recovers the defining summands of the mock theta function. -/
namespace Campbell

open PowerSeries OMA.S_oeis_a053253

private noncomputable def denom (k : ℕ) : ℚ⟦X⟧ :=
  (∏ j ∈ Finset.range k, (1 - (X : ℚ⟦X⟧) ^ (2 * j + 1))) ^ 2

private def shift (k : ℕ) : ℕ := 2 * k * (k + 1)

private noncomputable def remainder (k : ℕ) : ℚ⟦X⟧ :=
  X ^ shift k * ((denom k)⁻¹ * family (2*k+1) (2*k+1))

private theorem next_denom (k : ℕ) :
    (denom (k+1))⁻¹ * (1 - (X : ℚ⟦X⟧) ^ (2*k+1))^2 = (denom k)⁻¹ := by
  let f : ℚ⟦X⟧ := 1 - X ^ (2*k+1)
  have hc : PowerSeries.constantCoeff (f^2) ≠ 0 := by simp [f]
  have hs : denom (k+1) = denom k * f^2 := by simp [denom, f, Finset.prod_range_succ, mul_pow]
  change (denom (k+1))⁻¹ * f^2 = (denom k)⁻¹
  rw [hs, PowerSeries.mul_inv_rev]
  calc
    _ = (denom k)⁻¹ * ((f ^ 2)⁻¹ * f ^ 2) := by ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ hc, mul_one]

theorem from_diagonal (h : ∀ i : ℕ, (1 - (X : ℚ⟦X⟧)^(2*i+1))^2 * family (2*i+1) (2*i+1) =
    1 + X^(4*i+4) * family (2*(i+1)+1) (2*(i+1)+1)) (n : ℕ) :
    OMA.S_oeis_a053253.a n = PowerSeries.coeff n (family 1 1) := by
  have split (k : ℕ) : remainder k = omegaTerm k + remainder (k+1) := by
    have hpow : shift (k+1) = shift k + (4*k+4) := by unfold shift; ring
    change X ^ shift k * ((denom k)⁻¹ * family (2*k+1) (2*k+1)) =
      X ^ shift k * (denom (k+1))⁻¹ +
        X ^ shift (k+1) * ((denom (k+1))⁻¹ * family (2*(k+1)+1) (2*(k+1)+1))
    calc
      _ = (X ^ shift k * (denom (k+1))⁻¹) *
          ((1 - X ^ (2*k+1))^2 * family (2*k+1) (2*k+1)) := by
            rw [← next_denom k]
            ring
      _ = _ := by rw [h k, hpow, pow_add]; ring
  have telescope (k : ℕ) :
      family 1 1 = (∑ j ∈ Finset.range k, omegaTerm j) + remainder k := by
    induction k with
    | zero => simp [remainder, shift, denom]
    | succ k ih => rw [Finset.sum_range_succ, add_assoc, ← split k]; exact ih
  have high : ¬ shift (n+1) ≤ n := by unfold shift; nlinarith
  have hz : coeff n (remainder (n+1)) = 0 := by
    rw [remainder, coeff_X_pow_mul', if_neg high]
  simpa only [OMA.S_oeis_a053253.a, map_add, map_sum, hz, add_zero] using
    (congrArg (coeff n) (telescope (n+1))).symm

end Campbell

/- Apply the counting equivalence to the exact coefficient in the statement. -/
open Campbell in
theorem OMA.solution : type_of% @OMA.S_oeis_a053253.main := by
  intro n
  rw [from_diagonal diagonal, coeff_count]
  exact_mod_cast (Nat.card_congr (partsEquiv n)).symm
