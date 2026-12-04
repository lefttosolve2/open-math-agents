import OMAStatements.S_mo_393308

namespace OMA.X_mo_393308

open Finset PowerSeries OMA.S_mo_393308

private theorem z_pos (n : ℕ) (p : Multiset ℕ) : 0 < z n p := by
  refine Finset.prod_pos fun i hi => ?_
  have hi' : 0 < i := (Finset.mem_Icc.mp hi).1
  unfold factor
  positivity

private theorem density_pos {n : ℕ} (p : Nat.Partition n) : 0 < density p := by
  unfold density
  exact mul_pos (by positivity) (z_pos _ _)

private theorem inv_coeff (r a : ℕ) (hr : 0 < r) :
    coeff a (invOneSubPow ℚ r).val = ((r-1+a).choose (r-1) : ℚ) := by
  rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hr, coeff_mk]

private theorem inv_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, invOneSubPow ℚ (f i) = invOneSubPow ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [invOneSubPow_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, invOneSubPow_add]

private theorem mobius_inv : mobius * (1-X) = X := by
  rw [mobius, mul_assoc, ← pow_one (1-X), ← invOneSubPow_inv_eq_one_sub_pow ℚ 1]
  simp

private theorem mobius_coeff (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius^r) = if r ≤ j then ((j-1).choose (r-1) : ℚ) else 0 := by
  have hp (k : ℕ) : ((invOneSubPow ℚ 1).val)^k = (invOneSubPow ℚ k).val := by
    induction k with
    | zero => simp [invOneSubPow_zero]
    | succ k ih => rw [pow_succ, ih, invOneSubPow_add, Units.val_mul]
  rw [mobius, mul_pow, hp, coeff_X_pow_mul']
  split_ifs with h
  · rw [inv_coeff _ _ hr, show r-1+(j-r) = j-1 by omega]
  · rfl

private theorem part_positive {n : ℕ} (p : Nat.Partition n) (i : Idx p) :
    0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))

private theorem part_total {n : ℕ} (p : Nat.Partition n) : ∑ i, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

private theorem shape_length {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by simp [shape]

set_option maxHeartbeats 1000000 in
private theorem total_weight {n d : ℕ} (p : Nat.Partition n) (hn : 0 < n) :
    ∑ a : Alloc p d, weight p a = ((n+d-1).choose (n-1) : ℚ) := by
  have H : (∏ i : Idx p, (invOneSubPow ℚ (part p i)).val) = (invOneSubPow ℚ n).val := by
    change (∏ i : Idx p, Units.coeHom (PowerSeries ℚ) (invOneSubPow ℚ (part p i))) = _
    rw [← map_prod, inv_prod, part_total]
    rfl
  have h := congrArg (coeff d) H
  rw [PowerSeries.coeff_prod, inv_coeff _ _ hn] at h
  rw [show n-1+d = n+d-1 by omega] at h
  rw [← Finset.sum_coe_sort] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold weight
  exact Finset.prod_congr rfl fun i _ => (inv_coeff _ _ (part_positive p i)).symm

private theorem proj_numerator {n d : ℕ} (f : Profile n) (g : Profile (n+d)) :
    hall (transform d f) g =
      ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
        weight p a * g (shape p a) * density (shape p a) := by
  classical
  let K (q : Nat.Partition (n+d)) := g q * density q
  let H (p : Nat.Partition n) (a : Alloc p d) (q : Nat.Partition (n+d)) :=
    if shape p a = q then weight p a else 0
  have h₁ (q : Nat.Partition (n+d)) :
      transform d f q * g q * density q =
        ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d, H p a q * K q := by
    change ((∑ p, f p * ∑ a : Alloc p d, H p a q) * g q * density q) = _
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  unfold hall
  change (∑ q, transform d f q * g q * density q) = _
  simp_rw [h₁]
  calc
    _ = ∑ p : Nat.Partition n, ∑ q : Nat.Partition (n+d),
        f p * ∑ a : Alloc p d, H p a q * K q := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [H,K]
      have hsingle (q : Nat.Partition (n+d)) :
          (if shape p a = q then weight p a else 0) * (g q * density q) =
            if q = shape p a then weight p a * (g q * density q) else 0 := by
        by_cases he : q = shape p a
        · simp [he]
        · simp [he, Ne.symm he]
      simp_rw [hsingle]
      simp [mul_assoc]

private theorem z_cutoff {a b : ℕ} (hab : a ≤ b) (s : Multiset ℕ)
    (hs : ∀ i ∈ s, i ≤ a) : z b s = z a s := by
  symm
  unfold z
  refine Finset.prod_subset ?_ ?_
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hab⟩
  · intro i hi hnot
    have hn : i ∉ s := fun hm =>
      hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hs _ hm⟩)
    simp [factor, Multiset.count_eq_zero.mpr hn]

private theorem z_cons {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (q : Nat.Partition (n-r)) :
    z n (r ::ₘ q.parts) = ((r : ℚ) * (q.parts.count r + 1)) * z (n-r) q.parts := by
  have hcap : z n q.parts = z (n-r) q.parts :=
    z_cutoff (by omega) q.parts fun _ hi => q.le_of_mem_parts hi
  rw [← hcap]
  unfold z
  let c : ℚ := (r : ℚ) * (q.parts.count r + 1)
  have hfactor (i : ℕ) : factor i ((r ::ₘ q.parts).count i) =
      (if i = r then c else 1) * factor i (q.parts.count i) := by
    by_cases hi : i = r
    · subst i
      simp only [Multiset.count_cons_self, factor, pow_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ]
      dsimp [c]
      ring
    · simp [hi]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq_of_mem' _ _ (fun _ => c) (Finset.mem_Icc.mpr ⟨hr,hrn⟩)]

private noncomputable def partitionSum (t : ℚ) (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, t ^ p.parts.card / z n p.parts

private theorem part_weight_sum {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, (p.parts.count i : ℚ) * (i : ℚ) = n := by
  have hsubset : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hi),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩
  have hw : ∑ i ∈ Icc 1 n, p.parts.count i * i = n := by
    calc
      _ = ∑ i ∈ p.parts.toFinset, p.parts.count i * i := by
        symm
        refine Finset.sum_subset hsubset fun i _ hi => by
          have hn : i ∉ p.parts := by simpa using hi
          simp [Multiset.count_eq_zero.mpr hn]
      _ = p.parts.sum := by simpa [smul_eq_mul] using (Finset.sum_multiset_count p.parts).symm
      _ = n := p.parts_sum
  exact_mod_cast hw

private theorem part_fiber (t : ℚ) {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∑ p : Nat.Partition n, ((p.parts.count r : ℚ) * r) *
      (t ^ p.parts.card / z n p.parts) = t * partitionSum t (n-r) := by
  classical
  let F (p : Nat.Partition n) := ((p.parts.count r : ℚ) * r) *
      (t ^ p.parts.card / z n p.parts)
  have hz (p : Nat.Partition n) (hp : r ∉ p.parts) : F p = 0 := by
    simp [F, Multiset.count_eq_zero.mpr hp]
  change (∑ p, F p) = _
  have hfilter : (∑ p ∈ (Finset.univ.filter fun p : Nat.Partition n => r ∈ p.parts), F p) =
      ∑ p, F p :=
    Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => hz _ (by simpa using hp)
  rw [← hfilter]
  let e := Nat.Partition.partitionWithPartEquiv hr hrn
  have hsub : (∑ p ∈ (Finset.univ.filter fun p : Nat.Partition n => r ∈ p.parts), F p) =
      ∑ p : {p : Nat.Partition n // r ∈ p.parts}, F p.val := by
    exact (Finset.sum_subtype _ (fun _ => by simp) _)
  rw [hsub, ← e.symm.sum_comp, partitionSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have he := Nat.Partition.partitionWithPartEquiv_symm_apply_parts hr hrn q
  have hd : z (n-r) q.parts ≠ 0 := (z_pos _ _).ne'
  have hc : ((q.parts.count r : ℚ) + 1) ≠ 0 := by positivity
  have hr' : (r : ℚ) ≠ 0 := by positivity
  dsimp only [F, e]
  rw [he, Multiset.count_cons_self, Multiset.card_cons, pow_succ, Nat.cast_succ,
    z_cons hr hrn q]
  field_simp [hd,hc,hr']

private theorem partitionSum_recurrence (t : ℚ) (n : ℕ) :
    (n : ℚ) * partitionSum t n = t * ∑ k ∈ Finset.range n, partitionSum t k := by
  let F (p : Nat.Partition n) (r : ℕ) :=
    ((p.parts.count r : ℚ) * r) * (t ^ p.parts.card / z n p.parts)
  calc
    _ = ∑ p : Nat.Partition n, ∑ r ∈ Icc 1 n, F p r := by
      unfold partitionSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [F]
      rw [← Finset.sum_mul, part_weight_sum]
    _ = ∑ r ∈ Icc 1 n, ∑ p : Nat.Partition n, F p r := Finset.sum_comm
    _ = t * ∑ r ∈ Icc 1 n, partitionSum t (n-r) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr =>
        part_fiber t (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
    _ = _ := by
      congr 1
      refine Finset.sum_bij' (fun r _ => n-r) (fun k _ => n-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        have := Finset.mem_Icc.mp hr
        exact Finset.mem_range.mpr (by omega)
      · intro k hk
        have := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro r hr
        have := (Finset.mem_Icc.mp hr).2
        omega
      · intro k hk
        have := Finset.mem_range.mp hk
        omega

private theorem partitionSum_succ (t : ℚ) (n : ℕ) :
    ((n : ℚ)+1)*partitionSum t (n+1) = ((n : ℚ)+t)*partitionSum t n := by
  have h := partitionSum_recurrence t (n+1)
  rw [Nat.cast_succ, Finset.sum_range_succ, mul_add, ← partitionSum_recurrence] at h
  rw [h, add_mul]

private theorem partitionSum_zero (t : ℚ) : partitionSum t 0 = 1 := by
  simp [partitionSum, z]

private theorem doubleFactorial_step (n : ℕ) :
    Nat.doubleFactorial (2*(n+1)-1) = (2*n+1)*Nat.doubleFactorial (2*n-1) := by
  rw [show 2*(n+1)-1 = 2*n+1 by omega, Nat.doubleFactorial_add_one]

private theorem half_mass (n : ℕ) :
    rowScale n * partitionSum (1/2) n = (Nat.doubleFactorial (2*n-1) : ℚ) := by
  induction n with
  | zero => simp [rowScale, partitionSum_zero]
  | succ n ih =>
    rw [doubleFactorial_step, Nat.cast_mul]
    calc
      _ = 2 * rowScale n * (((n : ℚ)+1)*partitionSum (1/2) (n+1)) := by
        simp only [rowScale, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring
      _ = _ := by
        rw [partitionSum_succ, ← ih]
        push_cast
        ring

private theorem two_mass (n : ℕ) : partitionSum 2 n = (n : ℚ)+1 := by
  induction n with
  | zero => simp [partitionSum_zero]
  | succ n ih =>
    have h := partitionSum_succ 2 n
    rw [ih] at h
    have hp : (0 : ℚ) < (n : ℚ)+1 := by positivity
    apply (mul_right_inj' hp.ne').mp
    push_cast
    linear_combination h

private theorem partitionSum_pos {t : ℚ} (ht : 0 < t) (n : ℕ) :
    0 < partitionSum t n := by
  let P := Nat.Partition.indiscrete n
  have hp : 0 < t^P.parts.card / z n P.parts := div_pos (pow_pos ht _) (z_pos _ _)
  refine hp.trans_le ?_
  exact Finset.single_le_sum (fun p _ => div_nonneg (pow_nonneg ht.le _) (z_pos _ _).le)
    (Finset.mem_univ P)

private noncomputable def profile {n : ℕ} (u s : ℚ) (p : Nat.Partition n) : ℚ :=
  s * u ^ p.parts.card / density p

private theorem profile_density {n : ℕ} (u s : ℚ) (p : Nat.Partition n) :
    profile u s p * density p = s * u ^ p.parts.card :=
  div_mul_cancel₀ _ (density_pos p).ne'

private theorem profile_pair {n : ℕ} (u s t : ℚ) (p : Nat.Partition n) :
    profile u s p * (t*u^p.parts.card) =
      s*t*((u*u/2)^p.parts.card / z n p.parts) := by
  unfold profile density
  rw [div_pow, mul_pow]
  have h₂ : (2:ℚ)^p.parts.card ≠ 0 := by positivity
  field_simp [h₂,(z_pos _ _).ne']

private theorem hall_profile {n : ℕ} (u s t : ℚ) :
    hall (profile (n := n) u s) (profile u t) = s*t*partitionSum (u*u/2) n := by
  unfold hall partitionSum
  change (∑ p, profile u s p * profile u t p * density p) = _
  simp_rw [mul_assoc (profile u s _), profile_density, profile_pair, Finset.mul_sum]

private theorem transform_profile {n d : ℕ} (hn : 0 < n) (u s t : ℚ) :
    hall (transform d (profile (n := n) u s)) (profile u t) =
      ((n+d-1).choose (n-1) : ℚ) * (s*t*partitionSum (u*u/2) n) := by
  rw [proj_numerator]
  unfold partitionSum
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [mul_assoc (weight p _), profile_density, shape_length,
    ← mul_assoc (profile u s p), mul_comm (profile u s p) (weight p _),
    mul_assoc (weight p _)]
  rw [← Finset.sum_mul, total_weight p hn, profile_pair]

private theorem projection_profile {n d : ℕ} (hn : 0 < n)
    (u s t : ℚ) (hu : u ≠ 0) (ht : t ≠ 0) :
    projection (transform d (profile (n := n) u s)) (profile u t) =
      ((n+d-1).choose (n-1) : ℚ) *
        (s * partitionSum (u*u/2) n / (t * partitionSum (u*u/2) (n+d))) := by
  rw [projection, transform_profile hn, hall_profile]
  have hu' : 0 < u*u/2 := div_pos (mul_self_pos.mpr hu) (by norm_num)
  have hp := (partitionSum_pos hu' (n+d)).ne'
  field_simp [ht,hp]

private theorem row_profile (n : ℕ) : row n = profile 1 (rowScale n) := by
  funext p
  simp [row, profile, density]

private theorem col_profile (n : ℕ) :
    col n = profile (-2) ((-1:ℚ)^n * n.factorial) := by
  funext p
  unfold col profile density
  rw [pow_add, show (-2:ℚ) = (-1)*2 by norm_num, mul_pow]
  have h₂ : (2:ℚ)^p.parts.card ≠ 0 := by positivity
  field_simp [h₂,(z_pos _ _).ne']

private theorem row_projection (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n+d)) =
      ((n+d-1).choose (n-1) : ℚ) * Nat.doubleFactorial (2*n-1) /
        Nat.doubleFactorial (2*(n+d)-1) := by
  rw [row_profile, row_profile, projection_profile hn 1 _ _ one_ne_zero (by unfold rowScale; positivity)]
  norm_num only [one_mul]
  rw [half_mass, half_mass, mul_div_assoc]

private theorem col_projection (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n+d)) =
      (-1:ℚ)^(n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * (n+1).factorial /
        (n+d+1).factorial := by
  rw [col_profile, col_profile, projection_profile hn (-2) _ _ (by norm_num) (by positivity)]
  rw [show (-2:ℚ)*(-2)/2 = 2 by norm_num, two_mass, two_mass]
  have hf (m : ℕ) : (m.factorial : ℚ)*((m : ℚ)+1) = ((m+1).factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]
  have hD : (-1:ℚ)^(n+d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs : (-1:ℚ)^n / (-1)^(n+d) = (-1)^(n+(n+d)) := by
    apply (div_eq_iff hD).mpr
    rw [pow_add, mul_assoc, ← pow_two, ← pow_mul, mul_comm (n+d) 2, pow_mul]
    norm_num
  simp only [mul_assoc, hf, mul_div_mul_comm, hs]
  ring

theorem result : type_of% @OMA.S_mo_393308.main := by
  refine ⟨mobius_inv, mobius_coeff, ?_, row_projection, col_projection⟩
  intro n d f g
  rw [projection, proj_numerator]

end OMA.X_mo_393308

theorem OMA.solution : type_of% @OMA.S_mo_393308.main := OMA.X_mo_393308.result
