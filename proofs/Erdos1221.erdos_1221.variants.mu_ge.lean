import FormalConjectures.ErdosProblems.«1221»

section
open Filter Erdos1221 Finset

private lemma ua (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) j : unrolled a n (j + n) = unrolled a n j + 1 := by
  simp only [unrolled, dif_pos hn, Nat.add_div_right j hn]
  rw [congrArg (sortedPoint a n) (Fin.ext (Nat.add_mod_right j n) : (⟨(j + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j % n, Nat.mod_lt _ hn⟩)]
  push_cast; ring

private lemma uam (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) j m : unrolled a n (j + m * n) = unrolled a n j + m := by
  induction m with | zero => simp | succ k ih => rw [show j + (k + 1) * n = j + k * n + n by ring, ua a hn, ih]; push_cast; ring

private lemma umn (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k)) {n : ℕ} (hn : 0 < n) : StrictMono (unrolled a n) := fun j j' hjj => by
  simp only [unrolled, dif_pos hn]
  rcases (Nat.div_le_div_right hjj.le).lt_or_eq with hlt | heq
  · have : ((j / n : ℕ) : ℝ) + 1 ≤ (j' / n : ℕ) := by exact_mod_cast hlt
    linarith [show sortedPoint a n ⟨j % n, Nat.mod_lt _ hn⟩ < 1 from Int.fract_lt_one _, show 0 ≤ sortedPoint a n ⟨j' % n, Nat.mod_lt _ hn⟩ from Int.fract_nonneg _]
  · have hm : j % n < j' % n := by have := Nat.div_add_mod j n; have := Nat.div_add_mod j' n; rw [heq] at *; omega
    have hsm : StrictMono (sortedPoint a n) := (Tuple.monotone_sort (pts a n)).strictMono_of_injective fun _ _ hxy => (Tuple.sort (pts a n)).injective (Fin.ext (ha hxy))
    have := hsm (show (⟨j % n, Nat.mod_lt _ hn⟩ : Fin n) < ⟨j' % n, Nat.mod_lt _ hn⟩ from hm); rw [heq]; linarith

private lemma um (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) j : ∃ t < n, ∃ m : ℕ, unrolled a n j = Int.fract (a t) + m := by
  simp only [unrolled, dif_pos hn]; exact ⟨(Tuple.sort (pts a n) ⟨j % n, Nat.mod_lt _ hn⟩ : ℕ), Fin.is_lt _, j / n, rfl⟩

private lemma mu' (a : ℕ → ℝ) {n t : ℕ} (ht : t < n) (m : ℕ) : ∃ j, unrolled a n j = Int.fract (a t) + m := by
  have hn : 0 < n := by omega
  set k := (Tuple.sort (pts a n)).symm ⟨t, ht⟩
  refine ⟨k.1 + m * n, ?_⟩
  rw [uam a hn]; simp only [unrolled, dif_pos hn, Nat.div_eq_of_lt k.2, Nat.cast_zero, add_zero]
  rw [congrArg (sortedPoint a n) (Fin.ext (Nat.mod_eq_of_lt k.2) : (⟨k.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = k)]
  change pts a n (Tuple.sort (pts a n) k) + m = _; simp [k, pts]

private lemma lft {u v : ℕ → ℝ} (hu : StrictMono u) (hv : StrictMono v) (hsub : ∀ j, ∃ k, v k = u j)
    {A j0 : ℕ} (h0 : v A = u j0) (w : ℕ) (hw : ∀ k, A < k → k ≤ A + w → ∃ j, u j = v k) : v (A + w) = u (j0 + w) := by
  induction w with
  | zero => simpa using h0
  | succ w ih =>
    have ih' := ih fun k h1 h2 => hw k h1 (by omega)
    obtain ⟨j, hj⟩ := hw (A + (w + 1)) (by omega) le_rfl; obtain ⟨k', hk'⟩ := hsub (j0 + (w + 1))
    have : j0 + w < j := by rw [← hu.lt_iff_lt, hj, ← ih']; exact hv (by omega)
    have : A + w < k' := by rw [← hv.lt_iff_lt, hk', ih']; exact hu (by omega)
    have : j ≤ j0 + (w + 1) := by rw [← hu.le_iff_le, hj, ← hk']; exact hv.monotone (by omega)
    rw [← hj, show j = j0 + (w + 1) by omega]

private lemma rsm (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (r i : ℕ) : rSpan a N r i = rSpan a N r (i % N) := by
  unfold rSpan; have hi : i = i % N + i / N * N := by have := Nat.mod_add_div i N; rw [mul_comm] at this; omega
  conv_lhs => rw [hi, show i % N + i / N * N + r = i % N + r + i / N * N by ring]
  rw [uam a hN, uam a hN]; ring

private lemma mnl (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) r i : minSpan a N r ≤ rSpan a N r i := by
  rw [rsm a hN]; exact ciInf_le (Set.finite_range (fun j : Fin N => rSpan a N r j)).bddBelow ⟨i % N, Nat.mod_lt _ hN⟩

private lemma lmx (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) r i : rSpan a N r i ≤ maxSpan a N r := by
  rw [rsm a hN]; exact le_ciSup (Set.finite_range (fun j : Fin N => rSpan a N r j)).bddAbove ⟨i % N, Nat.mod_lt _ hN⟩

private lemma stp (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k)) {n r : ℕ} (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    ((r : ℝ) + 1) * minSpan a (n + 1) r ≤ r * maxSpan a n r := by
  let u := unrolled a
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n + 1 := by omega
  have hu : StrictMono (u n) := umn a ha hn0; have hv : StrictMono (u (n + 1)) := umn a ha hn1
  have hsub j : ∃ k, u (n + 1) k = u n j := by obtain ⟨t, ht, m, hm⟩ := um a hn0 j; obtain ⟨k, hk⟩ := mu' a (show t < n + 1 by omega) m; exact ⟨k, hk.trans hm.symm⟩
  obtain ⟨K, hK⟩ := mu' a (show n < n + 1 by omega) r
  have hKr : r ≤ K := by
    by_contra h
    have h1 : u (n + 1) K < K + 1 := by
      simp only [u, unrolled, dif_pos hn1]
      linarith [show sortedPoint a (n + 1) ⟨K % (n + 1), Nat.mod_lt _ hn1⟩ < 1 from Int.fract_lt_one _, show ((K / (n + 1) : ℕ) : ℝ) ≤ K by exact_mod_cast Nat.div_le_self K (n + 1)]
    have : (K : ℝ) + 1 ≤ r := by exact_mod_cast (show K + 1 ≤ r by omega)
    linarith [Int.fract_nonneg (a n)]
  let A := K - r; have hAK : K = A + r := by omega
  have hnew j : u n j ≠ u (n + 1) K := fun hj => by
    obtain ⟨t, ht, m, hm⟩ := um a hn0 j; dsimp only [u] at hj; rw [hm, hK] at hj
    have := congrArg Int.fract hj; rw [Int.fract_add_natCast, Int.fract_add_natCast, Int.fract_fract, Int.fract_fract] at this; have := ha this; omega
  have hold k (hk1 : A ≤ k) (hk2 : k ≤ A + 2 * r) (hkK : k ≠ K) : ∃ j, u n j = u (n + 1) k := by
    obtain ⟨t, ht, m, hm⟩ := um a hn1 k
    by_cases htn : t < n
    · obtain ⟨j, hj⟩ := mu' a htn m; exact ⟨j, hj.trans hm.symm⟩
    · exfalso; rw [show t = n by omega] at hm
      rcases le_or_gt r m with hmr | hmr
      · have e := uam a hn1 K (m - r); rw [hK, Nat.cast_sub hmr] at e
        have := hv.injective (show u (n + 1) (K + (m - r) * (n + 1)) = u (n + 1) k by dsimp [u]; rw [e, hm]; ring)
        rcases Nat.eq_zero_or_pos (m - r) with h0 | h0
        · rw [h0] at this; omega
        · have := Nat.le_mul_of_pos_left (n + 1) h0; omega
      · have e := uam a hn1 k (r - m); rw [hm, Nat.cast_sub hmr.le] at e
        have := hv.injective (show u (n + 1) (k + (r - m) * (n + 1)) = u (n + 1) K by dsimp [u]; rw [e, hK]; ring)
        have := Nat.le_mul_of_pos_left (n + 1) (show 0 < r - m by omega); omega
  obtain ⟨j0, hj0⟩ := hold A le_rfl (by omega) (by omega)
  have h1 w (hw : w ≤ r - 1) : u (n + 1) (A + w) = u n (j0 + w) := lft hu hv hsub hj0.symm w fun k hk1 hk2 => hold k (by omega) (by omega) (by omega)
  have h2 : u (n + 1) (A + r + 1) = u n (j0 + r) := by
    have e1 := h1 (r - 1) le_rfl; obtain ⟨j', hj'⟩ := hold (A + r + 1) (by omega) (by omega) (by omega); obtain ⟨k', hk'⟩ := hsub (j0 + r)
    have : j0 + (r - 1) < j' := by rw [← hu.lt_iff_lt, hj', ← e1]; exact hv (by omega)
    have : A + (r - 1) < k' := by rw [← hv.lt_iff_lt, hk', e1]; exact hu (by omega)
    have : k' ≠ K := fun h => hnew _ (h ▸ hk').symm
    have : j' ≤ j0 + r := by rw [← hu.le_iff_le, hj', ← hk']; exact hv.monotone (by omega)
    rw [← hj', show j' = j0 + r by omega]
  have h3 w (hw : w ≤ r - 1) : u (n + 1) (A + r + 1 + w) = u n (j0 + r + w) := lft hu hv hsub h2 w fun k hk1 hk2 => hold k (by omega) (by omega) (by omega)
  have hS : ∑ w ∈ range (r + 1), rSpan a (n + 1) r (A + w) = ∑ w ∈ range r, rSpan a n r (j0 + w) := by
    unfold rSpan; rw [sum_sub_distrib, sum_sub_distrib]
    have e1 : ∑ w ∈ range (r + 1), u (n + 1) (A + w + r) = ∑ w ∈ range r, u n (j0 + w + r) + u (n + 1) K := by
      rw [sum_range_succ']; congr 1
      · exact sum_congr rfl fun w hw => by rw [mem_range] at hw; rw [show A + (w + 1) + r = A + r + 1 + w by ring, h3 w (by omega), show j0 + r + w = j0 + w + r by ring]
      · rw [hAK]; ring_nf
    have e2 : ∑ w ∈ range (r + 1), u (n + 1) (A + w) = ∑ w ∈ range r, u n (j0 + w) + u (n + 1) K := by
      rw [sum_range_succ]; congr 1
      · exact sum_congr rfl fun w hw => h1 w (by rw [mem_range] at hw; omega)
      · rw [hAK]
    change (∑ w ∈ range (r + 1), u (n + 1) (A + w + r)) - _ = (∑ w ∈ range r, u n (j0 + w + r)) - _; rw [e1, e2]; ring
  have hlow : ((r : ℝ) + 1) * minSpan a (n + 1) r ≤ ∑ w ∈ range (r + 1), rSpan a (n + 1) r (A + w) :=
    (by simp : ((r : ℝ) + 1) * minSpan a (n + 1) r = ∑ _ ∈ range (r + 1), minSpan a (n + 1) r).trans_le (sum_le_sum fun w _ => mnl a hn1 r (A + w))
  have hup : ∑ w ∈ range r, rSpan a n r (j0 + w) ≤ r * maxSpan a n r := (sum_le_sum (g := fun _ => maxSpan a n r) fun w _ => lmx a hn0 r (j0 + w)).trans_eq (by simp)
  linarith

theorem OMA.solution : type_of% @Erdos1221.erdos_1221.variants.mu_ge := by
  intro r hr
  unfold mu; refine le_iInf₂ fun a ha => ?_
  by_contra! hcon; obtain ⟨x, hx1, hx2⟩ := exists_between hcon
  set c := x.toReal; rw [(ENNReal.ofReal_toReal (ne_top_of_lt hx2)).symm] at hx1 hx2
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg; have hc1 : c < 1 + 1 / (r : ℝ) := (ENNReal.ofReal_lt_ofReal_iff'.1 hx2).1
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hx1)
  have hrat n (hn : max n0 1 ≤ n) : maxSpan a n r < c * minSpan a n r := by
    have hN : 0 < n := by omega
    have hm : 0 < minSpan a n r := by
      have : Nonempty (Fin n) := ⟨⟨0, hN⟩⟩; obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => rSpan a n r j)
      unfold minSpan; rw [← hi]; unfold rSpan; linarith [umn a ha hN (show (i : ℕ) < i + r by omega)]
    have h := hn0 n (by omega); rw [← ENNReal.ofReal_div_of_pos hm] at h
    exact (div_lt_iff₀ hm).1 (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  let n1 := max (max n0 1) (2 * r); have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  let ρ : ℝ := c * r / (r + 1); have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (by positivity)).2 (by linarith [mul_lt_mul_of_pos_right hc1 hr0, show (1 + 1 / (r : ℝ)) * r = r + 1 by field_simp])
  have hiter k : maxSpan a (n1 + k) r ≤ ρ ^ k * maxSpan a n1 r := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hrat (n1 + k + 1) (by dsimp [n1]; omega); have h2 := stp a ha hr (show 2 * r ≤ n1 + k by dsimp [n1]; omega)
      have h3 : c * minSpan a (n1 + k + 1) r ≤ ρ * maxSpan a (n1 + k) r := by dsimp [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      calc maxSpan a (n1 + (k + 1)) r = maxSpan a (n1 + k + 1) r := by rw [add_assoc]
        _ ≤ ρ * maxSpan a (n1 + k) r := by linarith
        _ ≤ ρ * (ρ ^ k * maxSpan a n1 r) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * maxSpan a n1 r := by ring
  have ht : Tendsto (fun k : ℕ => ((n1 : ℝ) + k) * ρ ^ k * maxSpan a n1 r) atTop (nhds 0) := by
    have h3 := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (n1 : ℝ)).add (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1)).mul_const (maxSpan a n1 r)
    simp only [mul_zero, zero_add, zero_mul] at h3; exact h3.congr fun k => by ring
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hr0))
  have h4 := hk k le_rfl; have hN : 0 < n1 + k := by dsimp [n1]; omega
  have hsum (t : ℕ) : ∑ i ∈ range (n1 + k), rSpan a (n1 + k) t i = t := by
    unfold rSpan; induction t with
    | zero => simp
    | succ m ih =>
      let v := unrolled a (n1 + k)
      have e : ∑ i ∈ range (n1 + k), (v (i + (m + 1)) - v i) = ∑ i ∈ range (n1 + k), (v (i + m) - v i) + ∑ i ∈ range (n1 + k), (v (i + 1 + m) - v (i + m)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [show i + 1 + m = i + (m + 1) by omega]; ring
      change ∑ i ∈ range (n1 + k), (v (i + m) - v i) = m at ih
      change ∑ i ∈ range (n1 + k), (v (i + (m + 1)) - v i) = _; rw [e, ih, sum_range_sub (fun i => v (i + m)), zero_add, show n1 + k + m = m + (n1 + k) by omega]; dsimp only [v]; rw [ua a hN]; push_cast; ring
  have h5 : (r : ℝ) ≤ (n1 + k : ℕ) * maxSpan a (n1 + k) r := (hsum r) ▸ (sum_le_sum (g := fun _ => maxSpan a (n1 + k) r) fun i _ => lmx a hN r i).trans_eq (by simp)
  have h7 := mul_le_mul_of_nonneg_left (hiter k) (Nat.cast_nonneg (α := ℝ) (n1 + k))
  push_cast at h5 h7; nlinarith

end
