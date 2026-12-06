import FormalConjectures.ErdosProblems.«354»

open Finset Filter
open scoped Topology goldenRatio

private def R (a : ℕ → ℤ) (s : Set ℕ) (z : ℤ) : Prop :=
  ∃ t : Finset ℕ, (∀ i ∈ t, i ∈ s) ∧ ∑ i ∈ t, a i = z

private lemma ei (a : ℕ → ℤ) (c : Set ℕ) (b : ℕ → ℕ) (hb : Function.Injective b) (hbc : ∀ n, b n ∉ c)
    (L D : ℤ) (hi : ∀ z, L ≤ z → z ≤ L + D → R a c z) (hg : ∀ n, a (b n) ≤ D + 1 + ∑ j ∈ range n, a (b j)) :
    ∀ n z, L ≤ z → z ≤ L + D + ∑ j ∈ range n, a (b j) → R a (c ∪ b '' Set.Iio n) z := by
  classical
  intro n; induction n with
  | zero => intro z hz hz'; simpa using hi z hz (by simpa using hz')
  | succ n ih =>
    intro z hz hz'
    have hsub : c ∪ b '' Set.Iio n ⊆ c ∪ b '' Set.Iio (n + 1) :=
      Set.union_subset_union_right _ (Set.image_mono fun j hj => by simp only [Set.mem_Iio] at *; omega)
    by_cases hold : z ≤ L + D + ∑ j ∈ range n, a (b j)
    · obtain ⟨u, hu, rfl⟩ := ih z hz hold
      exact ⟨u, fun i hi => hsub (hu i hi), rfl⟩
    · rw [sum_range_succ] at hz'
      obtain ⟨u, hu, hsum⟩ := ih (z - a (b n)) (by have := hg n; omega) (by omega)
      have hn : b n ∉ u := fun hn => (hu _ hn).elim (hbc n) fun ⟨j, hj, heq⟩ => by
        have := hb heq; simp only [Set.mem_Iio] at hj; omega
      exact ⟨insert (b n) u, fun i hi => (mem_insert.1 hi).elim (fun h => h ▸ Or.inr ⟨n, by simp, rfl⟩)
        (fun hi => hsub (hu i hi)), by rw [sum_insert hn, hsum]; omega⟩

private lemma ic (a : ℕ → ℤ) (h : ∀ N, ∃ n ≥ N, a (n + 2) = a n + a (n + 1) + 1) :
    ∀ D : ℕ, ∃ K : ℕ, ∃ L : ℤ, ∀ z : ℤ, L ≤ z → z ≤ L + D → ∃ t : Finset ℕ, t ⊆ range K ∧ ∑ i ∈ t, a i = z
  | 0 => ⟨0, 0, fun z h1 h2 => ⟨∅, by simp, by simp; omega⟩⟩
  | D + 1 => by
    classical
    obtain ⟨K, L, ih⟩ := ic a h D; obtain ⟨n, hn, heq⟩ := h K
    refine ⟨n + 3, L + a n + a (n + 1), fun z hz hz' => ?_⟩
    by_cases hold : z ≤ L + a n + a (n + 1) + D
    · obtain ⟨t, ht, hsum⟩ := ih (z - a n - a (n + 1)) (by omega) (by omega)
      have hnt : ∀ m ≥ K, m ∉ t := fun m hm hmt => by have := mem_range.1 (ht hmt); omega
      refine ⟨insert n (insert (n + 1) t), fun i hi => ?_, by
        rw [sum_insert (by simp [hnt n hn]), sum_insert (hnt (n + 1) (by omega)), hsum]; omega⟩
      simp only [mem_insert, mem_range] at hi ⊢
      rcases hi with rfl | rfl | hi
      · omega
      · omega
      · have := mem_range.1 (ht hi); omega
    · obtain ⟨t, ht, hsum⟩ := ih (z - a (n + 2)) (by omega) (by omega)
      have hnot : n + 2 ∉ t := fun hi => by have := mem_range.1 (ht hi); omega
      exact ⟨insert (n + 2) t, fun i hi => (mem_insert.1 hi).elim (fun h => h ▸ by simp)
        (fun hi => mem_range.2 (by have := mem_range.1 (ht hi); omega)), by rw [sum_insert hnot, hsum]; omega⟩

private lemma bfz (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n < 1) (hr : ∀ n, f (n + 2) = f n + f (n + 1)) :
    ∀ n, f n = 0 := by
  have hsec (g : ℕ → ℝ) (g0 : ∀ n, 0 ≤ g n) (g1 : ∀ n, g n < 1) (gr : ∀ n, g (n + 2) = g n + g (n + 1)) : g 1 = 0 := by
    have hm : Monotone (fun n => g (n + 1)) := monotone_nat_of_le_succ fun n => by linarith [gr n, g0 n]
    have hl : ∀ n : ℕ, (n : ℝ) * g 1 ≤ g (n + 2) := fun n => by
      induction n with
      | zero => simpa using g0 2
      | succ n ih => have := hm (Nat.zero_le n); have := gr (n + 1); push_cast; linarith
    refine le_antisymm (by_contra fun hp => ?_) (g0 1)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / g 1)
    linarith [(div_lt_iff₀ (lt_of_not_ge hp)).1 hn, hl n, g1 (n + 2)]
  have hs (n : ℕ) : f (n + 1) = 0 :=
    hsec (fun j => f (n + j)) (fun _ => h0 _) (fun _ => h1 _) fun j => by simpa [Nat.add_assoc] using hr (n + j)
  rintro (_ | n)
  · linarith [hr 0, hs 0, hs 1]
  · exact hs n

private noncomputable def gf (u : ℝ) (n : ℕ) : ℤ := ⌊u * φ ^ n⌋

private lemma rr (u : ℝ) (n : ℕ) : u * φ ^ (n + 2) = u * φ ^ n + u * φ ^ (n + 1) := by
  rw [pow_add, Real.goldenRatio_sq, pow_succ]; ring

private lemma lc (u : ℝ) (hu : 0 < u) (N : ℕ) :
    ∃ n ≥ N, gf u (n + 2) = gf u n + gf u (n + 1) + 1 := by
  by_contra! h
  have hr (n : ℕ) (hn : N ≤ n) : gf u (n + 2) = gf u n + gf u (n + 1) := by
    have := rr u n
    have := Int.floor_le (u * φ ^ n); have := Int.floor_le (u * φ ^ (n + 1)); have := Int.floor_le (u * φ ^ (n + 2))
    have := Int.lt_floor_add_one (u * φ ^ n); have := Int.lt_floor_add_one (u * φ ^ (n + 1)); have := Int.lt_floor_add_one (u * φ ^ (n + 2))
    have : gf u n + gf u (n + 1) < gf u (n + 2) + 1 := by unfold gf; exact_mod_cast (by linarith : (⌊u * φ ^ n⌋ : ℝ) + ⌊u * φ ^ (n + 1)⌋ < (⌊u * φ ^ (n + 2)⌋ : ℝ) + 1)
    have : gf u (n + 2) < gf u n + gf u (n + 1) + 2 := by unfold gf; exact_mod_cast (by linarith : (⌊u * φ ^ (n + 2)⌋ : ℝ) < (⌊u * φ ^ n⌋ : ℝ) + ⌊u * φ ^ (n + 1)⌋ + 2)
    have := h n hn; omega
  have hz := bfz (fun j => u * φ ^ (N + j) - gf u (N + j))
    (fun _ => sub_nonneg.2 (Int.floor_le _)) (fun _ => Int.fract_lt_one _) fun j => by
      have := rr u (N + j)
      have : (gf u (N + j + 2) : ℝ) = gf u (N + j) + gf u (N + j + 1) := by exact_mod_cast hr (N + j) (by omega)
      simp only [← Nat.add_assoc]; linarith
  have h0 : u * φ ^ N = gf u N := by simpa using sub_eq_zero.1 (hz 0)
  have h1 : u * φ ^ (N + 1) = gf u (N + 1) := sub_eq_zero.1 (hz 1)
  refine Real.goldenRatio_irrational.ne_rational (gf u (N + 1)) (gf u N) <|
    (eq_div_iff (by rw [← h0]; positivity)).2 ?_
  rw [← h0, ← h1, pow_succ]; ring

private lemma ft (u : ℝ) (hu : 0 < u) : ∃ K : ℕ, ∀ n ≥ K, 1 ≤ gf u n ∧ gf u (n + 1) ≤ 2 * gf u n := by
  have ht : Tendsto (fun n : ℕ => u * φ ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).const_mul_atTop hu
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((ht.eventually_ge_atTop 1).and (ht.eventually_ge_atTop (2 / (2 - φ))))
  refine ⟨K, fun n hn => ⟨Int.le_floor.2 (by simpa using (hK n hn).1), ?_⟩⟩
  have hmul : 2 ≤ u * φ ^ n * (2 - φ) := (div_le_iff₀ (sub_pos.2 Real.goldenRatio_lt_two)).1 (hK n hn).2
  have := Int.lt_floor_add_one (u * φ ^ n)
  have hnxt := Int.floor_le (u * φ ^ (n + 1))
  rw [pow_succ] at hnxt
  exact_mod_cast (by unfold gf; rw [pow_succ]; nlinarith : (gf u (n + 1) : ℝ) ≤ 2 * gf u n)

theorem OMA.solution : type_of% @Erdos354.erdos_354.parts.ii := by
  classical
  let γ := Real.sqrt φ
  have hγsq : γ ^ 2 = φ := Real.sq_sqrt Real.goldenRatio_pos.le
  have hγ : γ ∈ Set.Ioo (1 : ℝ) 2 := ⟨(Real.lt_sqrt (by norm_num)).2 (by simpa using Real.one_lt_goldenRatio),
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [Real.goldenRatio_lt_two])⟩
  refine ⟨γ, hγ, fun u hu _ _ _ => ?_⟩
  have hev (n : ℕ) : ⌊γ ^ (2 * n) * u⌋ = gf u n := by rw [pow_mul, hγsq, mul_comm]; rfl
  have hodd (n : ℕ) : ⌊γ ^ (2 * n + 1) * u⌋ = gf (u * γ) n := by
    unfold gf; congr 1; rw [pow_add, pow_mul, hγsq, pow_one]; ring
  obtain ⟨K, hK⟩ := ft (u * γ) (mul_pos hu (zero_lt_one.trans hγ.1))
  let b (n : ℕ) := 2 * (K + n) + 1
  let a (n : ℕ) := ⌊γ ^ n * u⌋
  let c : Set ℕ := {n | n % 2 = 0}
  let D := (gf (u * γ) K).toNat
  have hD : (D : ℤ) = gf (u * γ) K := Int.toNat_of_nonneg (by linarith [(hK K le_rfl).1])
  have hpos (n : ℕ) : 1 ≤ a (b n) := by simpa [a, b, hodd] using (hK (K + n) (by omega)).1
  have hgap : ∀ n, a (b n) ≤ (D : ℤ) + 1 + ∑ j ∈ range n, a (b j) := by
    have hd : ∀ n, gf (u * γ) (K + n) ≤ gf (u * γ) K + ∑ j ∈ range n, gf (u * γ) (K + j) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ]; have := (hK (K + n) (by omega)).2; rw [Nat.add_assoc] at this; omega
    intro n; simpa [a, b, hodd, hD] using (by have := hd n; omega : gf (u * γ) (K + n) ≤ gf (u * γ) K + 1 + ∑ j ∈ range n, gf (u * γ) (K + j))
  obtain ⟨_, L, hL⟩ := ic (gf u) (lc u hu) D
  have hinit (z : ℤ) (h1 : L ≤ z) (h2 : z ≤ L + D) : R a c z := by
    obtain ⟨t, _, ht⟩ := hL z h1 h2
    refine ⟨t.image (2 * ·), fun i hi => by obtain ⟨_, _, rfl⟩ := mem_image.1 hi; simp [c], ?_⟩
    rw [sum_image fun _ _ _ _ h => by omega]; simpa [a, hev] using ht
  rw [IsAddCompleteNatSeq', eventually_atTop]
  refine ⟨L, fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (z - L)
  have hsum : (n : ℤ) ≤ ∑ j ∈ range n, a (b j) := by simpa using sum_le_sum fun j (_ : j ∈ range n) => hpos j
  obtain ⟨t, _, ht⟩ := ei a c b (fun _ _ h => by dsimp [b] at h; omega) (fun _ => by simp [b, c]) L D hinit hgap n z hz (by omega)
  refine ⟨t.image (2 * ·), ?_⟩
  rw [sum_image fun _ _ _ _ h => by omega]
  simpa [Erdos354.FloorMultiples.interleave, Erdos354.FloorMultiples, a] using ht.symm
