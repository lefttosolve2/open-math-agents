import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1

-- Credit: @bioshazard

namespace Erdos1052SizeEight.TerminalBounds

theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

-- p + 1 = 2 * c * (2^e * m) with m odd, for an odd prime p and an odd c ∣ p + 1.
theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem parent_floor {p q bound small : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 q) (hd : q ∣ p + 1) (hsq : ¬ q * q ∣ p + 1)
    (hbound : bound + 1 ≤ 2 * q * small)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → small ≤ r)
    (hpure : ∀ e, p + 1 = 2 * q * 2 ^ e → bound ≤ p) : bound ≤ p := by
  obtain ⟨e, m, hm, heq⟩ := split_odd hp hp2 hc hd
  by_cases hm1 : m = 1
  · exact hpure e (by simpa [hm1] using heq)
  obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hm hm1
  have hrd : r ∣ p + 1 := ⟨2 * q * 2 ^ e * k, by rw [heq]; ring⟩
  have hrq : r ≠ q := by
    rintro rfl
    exact hsq ⟨2 * 2 ^ e * k, by rw [heq]; ring⟩
  have hrs := hother r hr hr2 hrq hrd
  have hmul : small ≤ 2 ^ e * (r * k) :=
    hrs.trans ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
  have hcmp := hbound.trans (Nat.mul_le_mul_left (2 * q) hmul)
  omega

theorem pure_parent_19 {p e : ℕ} (hp : p.Prime)
    (h37 : p ≠ 37) (h151 : p ≠ 151) (h607 : p ≠ 607)
    (heq : p + 1 = 2 * 19 * 2 ^ e) : 67753 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 11 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 11 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> first
    | exact h37 (by decide)
    | exact h151 (by decide)
    | exact h607 (by decide)
    | norm_num at hp

theorem pure_parent_991 {p e : ℕ} (hp : p.Prime) (h7927 : p ≠ 7927)
    (heq : p + 1 = 2 * 991 * 2 ^ e) : 2029567 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 10 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 991 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> first
    | exact h7927 (by decide)
    | norm_num at hp

theorem pure_parent_7927 {p e : ℕ} (hp : p.Prime)
    (heq : p + 1 = 2 * 7927 * 2 ^ e) : 49955953 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 12 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 12 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 7927 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> norm_num at hp


end Erdos1052SizeEight.TerminalBounds

namespace Erdos1052SizeEight.PathEnvelope

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem generic_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    generic q ≤ generic p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold generic
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fold_max_le {xs : List ℚ} {a bound : ℚ} (ha : a ≤ bound)
    (hx : ∀ x ∈ xs, x ≤ bound) : xs.foldl max a ≤ bound := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

theorem init_le_fold_max (xs : List ℚ) (a : ℚ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem mem_le_fold_max {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) (a : ℚ) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right a x).trans (init_le_fold_max ys (max a x))
    · exact ih h (max a y)

private def weight (children : ℕ → List ℕ) (tail : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0, c => generic c
  | d + 1, c => (1 + 1 / (c : ℚ)) *
    ((children c).map (weight children tail d)).foldl max (generic (tail c))

variable {children : ℕ → List ℕ} {tail : ℕ → ℕ}

theorem weight_bounds
    (hchildren : ∀ c, 2 ≤ c → ∀ p ∈ children c, 2 * c ≤ p + 1)
    (htail : ∀ c, 2 ≤ c → 2 * c ≤ tail c + 1)
    (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ weight children tail d c ∧
      weight children tail d c ≤ generic c := by
  induction d generalizing c with
  | zero => exact ⟨one_add_le_B hc, le_rfl⟩
  | succ d ih =>
    have ht := htail c hc
    have hbase : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
    change _ ≤ (1 + 1 / (c : ℚ)) *
      ((children c).map (weight children tail d)).foldl max (generic (tail c)) ∧
      (1 + 1 / (c : ℚ)) *
      ((children c).map (weight children tail d)).foldl max (generic (tail c)) ≤ _
    constructor
    · apply le_mul_of_one_le_right hbase
      refine le_trans ?_ (init_le_fold_max _ _)
      have htc : (2 : ℚ) ≤ tail c := by exact_mod_cast (show 2 ≤ tail c by omega)
      unfold generic
      rw [le_div_iff₀ (by linarith)]
      linarith
    · let bound := ((children c).map generic).foldl max (generic (tail c))
      have hfun (p : ℕ) (hp : p ∈ children c) : weight children tail d p ≤ generic p :=
        (ih (by have := hchildren c hc p hp; omega)).2
      have hf : ((children c).map (weight children tail d)).foldl max (generic (tail c)) ≤ bound := by
        apply fold_max_le (init_le_fold_max _ _)
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hfun p hp).trans (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _)
      refine (mul_le_mul_of_nonneg_left hf hbase).trans ?_
      have hpos : 0 < 1 + 1 / (c : ℚ) := by positivity
      change (1 + 1 / (c : ℚ)) * bound ≤ generic c
      rw [mul_comm, ← le_div_iff₀ hpos]
      change ((children c).map generic).foldl max (generic (tail c)) ≤ _
      apply fold_max_le
      · exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, generic] using B_step hc ht)
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (le_div_iff₀ hpos).mpr
          (by simpa [mul_comm, generic] using B_step hc (hchildren c hc p hp))

theorem weight_step_of_child {c p d : ℕ} (hp : p ∈ children c) :
    (1 + 1 / (c : ℚ)) * weight children tail d p ≤ weight children tail (d + 1) c := by
  exact mul_le_mul_of_nonneg_left
    (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _) (by positivity)

theorem weight_step_of_tail {c p d : ℕ} (ht : 2 ≤ tail c) (hp : tail c ≤ p) :
    (1 + 1 / (c : ℚ)) * generic p ≤ weight children tail (d + 1) c := by
  exact mul_le_mul_of_nonneg_left
    ((generic_antitone ht hp).trans (init_le_fold_max _ _)) (by positivity)

theorem weight_antitone_succ
    (hchildren : ∀ c, 2 ≤ c → ∀ p ∈ children c, 2 * c ≤ p + 1)
    (htail : ∀ c, 2 ≤ c → 2 * c ≤ tail c + 1)
    (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    weight children tail (d + 1) c ≤ weight children tail d c := by
  induction d generalizing c with
  | zero => exact (weight_bounds hchildren htail 1 hc).2
  | succ d ih =>
    simp only [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine fold_max_le (init_le_fold_max _ _) fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hcp := hchildren c hc p hp
    exact (ih (by omega : 2 ≤ p)).trans (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _)



end Erdos1052SizeEight.PathEnvelope

namespace Erdos1052SizeEight.FourthCertificate

private def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 73, 79,
   83, 113, 127, 131, 137, 149, 173, 193, 199, 211, 257, 281, 383, 499, 547, 673,
   827, 829, 1087, 1151, 1951, 2017]

private def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def pathWeight : ℕ → ℕ → ℚ
  | 0, p => generic p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (pathWeight depth)
    (1 + 1 / (p : ℚ)) * bounds.foldl max (generic (512 * p - 1))

private def leafIncrement (u : ℕ) : ℚ :=
  let evenStart := u % 3 != 1
  let powers := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let candidates := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  ((candidates.map (pathWeight 2)).prod *
    (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8))) - 1

private def support (q : ℕ) : List ℕ := [q, 65537, 414721, 44479210368001]

private def compositeReciprocals (q : ℕ) : ℚ :=
  ((support q).map (fun (p : ℕ) => (p : ℚ) / ((p : ℚ) - 1))).prod - 1 -
    ((support q).map (fun (p : ℕ) => 1 / (p : ℚ))).sum

private def budget (q : ℕ) : ℚ :=
  leafIncrement q + leafIncrement 65537 + leafIncrement 414721 +
    4 / (3 * (44479210368001 : ℚ) - 4) +
    (4 * (q : ℚ) / (3 * (q : ℚ) - 4)) * compositeReciprocals q

private def passesBudget (q : ℕ) : Bool :=
  !passesTrial q || decide (budget q < 49 / 200000)

-- The separate chunks limit the number of reductions the kernel retains at once.
private def screenChunk (start : ℕ) : Bool :=
  (List.range 24).all fun i => passesBudget (3931 + 2 * (start + i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem screen_chunks (j : ℕ) (hj : j < 39) : screenChunk (24 * j) = true := by
  interval_cases j <;> decide +kernel

theorem screen {q : ℕ} (hlo : 3931 ≤ q) (hhi : q < 5800) (hodd : q % 2 = 1)
    (htrial : passesTrial q = true) : budget q < 49 / 200000 := by
  let i := (q - 3931) / 2
  let j := i / 24
  let k := i % 24
  have hq : q = 3931 + 2 * (24 * j + k) := by
    dsimp [i, j, k]
    omega
  have hj : j < 39 := by dsimp [i, j]; omega
  have hk : k < 24 := Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.mp (screen_chunks j hj) k (List.mem_range.mpr hk)
  change passesBudget (3931 + 2 * (24 * j + k)) = true at h
  rw [← hq] at h
  simpa [passesBudget, htrial] using h


end Erdos1052SizeEight.FourthCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem spacing {u p q j k : ℕ} (hp : p + 1 = 2 ^ j * u)
    (hq : q + 1 = 2 ^ k * u) (hp3 : (p + 1) % 3 = 2)
    (hq3 : (q + 1) % 3 = 2) (hlt : p < q) : 4 * (p + 1) ≤ q + 1 := by
  have hjk : j < k := by
    by_contra hn
    have hh : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hh' := Nat.mul_le_mul_right u hh
    omega
  have hgap : j + 2 ≤ k := by
    by_contra hn
    have he : k = j + 1 := by omega
    rw [he, pow_succ] at hq
    have hdouble : q + 1 = 2 * (p + 1) := by rw [hq, hp]; ring
    omega
  have hh : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgap
  calc
    4 * (p + 1) = 2 ^ (j + 2) * u := by rw [hp, pow_add]; ring
    _ ≤ 2 ^ k * u := Nat.mul_le_mul_right u hh
    _ = q + 1 := hq.symm

theorem head_tail (Q H : Finset ℕ) (β : ℕ → ℚ) (X : ℕ)
    (hX : 4 ≤ X) (hβ1 : ∀ p ∈ Q ∪ H, 1 ≤ β p)
    (hβG : ∀ p ∈ Q, β p ≤ generic p)
    (hhead : ∀ p ∈ Q, p + 1 < X → p ∈ H)
    (hspace : ∀ p ∈ Q, ∀ q ∈ Q, p < q → 4 * (p + 1) ≤ q + 1) :
    ∏ p ∈ Q, β p ≤ (∏ p ∈ H, β p) *
      (3 * (X : ℚ) / (3 * (X : ℚ) - 8)) := by
  classical
  let small := Q.filter (fun p => p + 1 < X)
  let large := Q.filter (fun p => ¬ p + 1 < X)
  have hsplit : (∏ p ∈ small, β p) * (∏ p ∈ large, β p) = ∏ p ∈ Q, β p :=
    Finset.prod_filter_mul_prod_filter_not Q (fun p => p + 1 < X) β
  have hs : small ⊆ H := fun p hp => hhead p (Finset.mem_filter.mp hp).1
    (Finset.mem_filter.mp hp).2
  have hsmall : ∏ p ∈ small, β p ≤ ∏ p ∈ H, β p :=
    Finset.prod_le_prod_of_subset_of_one_le hs
      (fun p hp => (zero_le_one.trans (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1))))
      (fun p hp _ => hβ1 p (Finset.mem_union_right _ hp))
  have hlarge : ∏ p ∈ large, β p ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
    refine (Finset.prod_le_prod (g := generic)
      (fun p hp => zero_le_one.trans (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)))
      (fun p hp => hβG p (Finset.mem_filter.mp hp).1)).trans ?_
    exact quad_tail large.card large X rfl hX
      (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp q hq => hspace p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  rw [← hsplit]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hp => zero_le_one.trans
      (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)))
    (Finset.prod_nonneg fun p hp => zero_le_one.trans
      (hβ1 p (Finset.mem_union_right _ hp)))

theorem of_fibers (L : Finset ℕ) (f : ℕ → ℕ) (β : ℕ → ℚ) (w : ℕ → ℚ) (D : ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p)
    (hw : ∀ u ∈ L.image f, 0 ≤ w u)
    (hfiber : ∀ u ∈ L.image f, ∏ p ∈ L.filter (fun p => f p = u), β p ≤ 1 + w u)
    (hbudget : ∑ u ∈ L.image f, w u ≤ D) (hD : D < 1) :
    ∏ p ∈ L, β p ≤ 1 / (1 - D) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := L.image f)
    (fun p hp => Finset.mem_image_of_mem f hp)]
  refine (Finset.prod_le_prod
    (fun u _ => Finset.prod_nonneg fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    hfiber).trans ?_
  have hprod := one_sub_sum_mul_prod_le (L.image f) w hw
  have hnonneg : 0 ≤ ∏ u ∈ L.image f, (1 + w u) :=
    Finset.prod_nonneg fun u hu => by linarith [hw u hu]
  rw [le_div_iff₀ (by linarith)]
  have hfactor : 1 - D ≤ 1 - ∑ u ∈ L.image f, w u := by linarith
  calc
    (∏ u ∈ L.image f, (1 + w u)) * (1 - D) ≤
        (1 - ∑ u ∈ L.image f, w u) * ∏ u ∈ L.image f, (1 + w u) := by
      rw [mul_comm (∏ u ∈ L.image f, (1 + w u))]
      exact mul_le_mul_of_nonneg_right hfactor hnonneg
    _ ≤ 1 := hprod


end Erdos1052SizeEight.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem composite_mass (N U : Finset ℕ) (hN : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ∉ N ∧
      ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ (∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1)) -
      1 - ∑ p ∈ N, 1 / (p : ℚ) := by
  classical
  have h1N : 1 ∉ N := fun h => Nat.not_prime_one (hN 1 h)
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hd : Disjoint N U := Finset.disjoint_left.mpr fun p hp hu => (hU p hu).2.2.1 hp
  have hs := smooth_recip N hN (insert 1 (N ∪ U)) (fun u hu => by
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact ⟨one_ne_zero, fun p hp hdiv => False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))⟩
    rcases Finset.mem_union.mp hu with hn | hu
    · exact ⟨(hN u hn).ne_zero, fun p hp hdiv => by
        have he := (Nat.prime_dvd_prime_iff_eq hp (hN u hn)).mp hdiv
        simpa [he] using hn⟩
    · exact ⟨(hU u hu).1, (hU u hu).2.2.2⟩)
  have h1union : 1 ∉ N ∪ U := by simp [h1N, h1U]
  rw [Finset.sum_insert h1union, Finset.sum_union hd] at hs
  simp only [Nat.cast_one, div_one] at hs
  linarith

theorem weight_sum_le (N U : Finset ℕ) (w : ℕ → ℚ) (C : ℚ)
    (hC : 0 ≤ C) (hN : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N)
    (hNw : ∀ p ∈ N, 0 ≤ w p)
    (hUw : ∀ u ∈ U, u ∉ N → w u ≤ C * (1 / (u : ℚ))) :
    ∑ u ∈ U, w u ≤ (∑ p ∈ N, w p) +
      C * ((∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1)) - 1 - ∑ p ∈ N, 1 / (p : ℚ)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not U (fun u => u ∈ N) w]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u hu _ => hNw u hu)
  · have ht := composite_mass N (U.filter (fun u => u ∉ N)) hN (fun u hu => by
      obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hu
      exact ⟨(hU u hmem).1, (hU u hmem).2.1, hnot, (hU u hmem).2.2⟩)
    calc
      (∑ u ∈ U with u ∉ N, w u) ≤ ∑ u ∈ U with u ∉ N, C * (1 / (u : ℚ)) :=
        Finset.sum_le_sum fun u hu => hUw u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
      _ = C * (∑ u ∈ U with u ∉ N, 1 / (u : ℚ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hC


theorem decomposed_mass (A B q : ℚ) (hq : 1 < q) :
    A * (q / (q - 1)) - 1 - (B + 1 / q) =
      (A - 1 - B) + (A - 1) / (q - 1) + 1 / (q * (q - 1)) := by
  have hn : q ≠ 0 := by linarith
  have hd : q - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem mass_antitone (A B q r : ℚ) (hA : 1 ≤ A) (hq : 1 < q) (hqr : q ≤ r) :
    A * (r / (r - 1)) - 1 - (B + 1 / r) ≤
      A * (q / (q - 1)) - 1 - (B + 1 / q) := by
  rw [decomposed_mass A B r (hq.trans_le hqr), decomposed_mass A B q hq]
  have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hA) (by linarith : 0 < q - 1)
    (by linarith : q - 1 ≤ r - 1)
  have h2 := one_div_le_one_div_of_le (by positivity : 0 < q * (q - 1))
    (mul_le_mul hqr (by linarith : q - 1 ≤ r - 1) (by linarith) (by linarith))
  linarith


end Erdos1052SizeEight.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem high_fourth_budget (q : ℕ) (hq : 5800 ≤ q)
    (N U : Finset ℕ) (hN : N = {q, 65537, 414721, 44479210368001})
    (hqF : q ≠ 65537) (hqM : q ≠ 414721) (hqL : q ≠ 44479210368001)
    (hprime : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      49 / 200000 := by
  classical
  let w (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let C : ℚ := (4 / 3) * (3 * 3931 / (3 * 3931 - 4))
  let V := insert 65537 U
  let W := V.erase 65537
  change ∑ u ∈ U, w u ≤ _
  have hF : 65537 ∈ N := by rw [hN]; simp
  have hV : ∀ u ∈ V, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := by
    intro u hu
    rcases Finset.mem_insert.mp hu with h | h
    · subst u
      refine ⟨by decide, by decide, fun r hr hd => ?_⟩
      have he := (Nat.prime_dvd_prime_iff_eq hr (hprime _ hF)).mp hd
      simpa [he] using hF
    · exact hU u h
  have hVge (u : ℕ) (hu : u ∈ V) : 3931 ≤ u := by
    have hmem := (hV u hu).2.2 u.minFac (Nat.minFac_prime (hV u hu).2.1) (Nat.minFac_dvd u)
    have hl := Nat.minFac_le (Nat.pos_of_ne_zero (hV u hu).1)
    simp only [hN, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hWsub : W ⊆ V := Finset.erase_subset ..
  have hWsum : ∑ u ∈ W, w u ≤ C * ∑ u ∈ W, 1 / (u : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => xw_le (c := 3931) (by decide) (hVge u (hWsub hu))
  have hUV : ∑ u ∈ U, w u ≤ ∑ u ∈ V, w u := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 65537 U) ?_
    intro u hu _
    have hge : (3931 : ℚ) ≤ u := by exact_mod_cast hVge u hu
    unfold w
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have hFV : 65537 ∈ V := by simp [V]
  have hFW : 65537 ∉ W := Finset.notMem_erase 65537 V
  have h1V : 1 ∉ V := fun h => (hV 1 h).2.1 rfl
  have hs := smooth_recip N hprime (insert 1 V) (fun u hu => by
    rcases Finset.mem_insert.mp hu with h | h
    · subst u
      exact ⟨one_ne_zero, fun r hr hd => False.elim (hr.ne_one (Nat.dvd_one.mp hd))⟩
    · exact ⟨(hV u h).1, (hV u h).2.2⟩)
  have hsplit (f : ℕ → ℚ) : ∑ u ∈ V, f u = f 65537 + ∑ u ∈ W, f u := by
    rw [← Finset.insert_erase hFV, Finset.sum_insert hFW]
  rw [Finset.sum_insert h1V, hsplit] at hs
  simp only [Nat.cast_one, div_one] at hs
  have hq' : (5800 : ℚ) ≤ q := by exact_mod_cast hq
  have hf : (q : ℚ) / ((q : ℚ) - 1) ≤ 5800 / 5799 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hprod : ∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1) ≤
      (5800 / 5799 : ℚ) * (65537 / 65536) * (414721 / 414720) *
        (44479210368001 / 44479210368000) := by
    rw [hN, Finset.prod_insert (by simpa using And.intro hqF (And.intro hqM hqL))]
    rw [Finset.prod_insert (by decide : 65537 ∉ ({414721, 44479210368001} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : 414721 ∉ ({44479210368001} : Finset ℕ)),
      Finset.prod_singleton]
    calc
      _ ≤ (5800 / 5799 : ℚ) * ((65537 / 65536) * ((414721 / 414720) *
          (44479210368001 / 44479210368000))) := by
        have hco : (0 : ℚ) ≤ (65537 / 65536) * ((414721 / 414720) *
          (44479210368001 / 44479210368000)) := by norm_num
        have he : ((65537 : ℕ) : ℚ) / (((65537 : ℕ) : ℚ) - 1) *
            (((414721 : ℕ) : ℚ) / (((414721 : ℕ) : ℚ) - 1) *
            (((44479210368001 : ℕ) : ℚ) / (((44479210368001 : ℕ) : ℚ) - 1))) =
            (65537 / 65536 : ℚ) * ((414721 / 414720) *
            (44479210368001 / 44479210368000)) := by norm_num
        rw [he]
        exact mul_le_mul_of_nonneg_right hf hco
      _ = _ := by ring
  have hmass : ∑ u ∈ W, 1 / (u : ℚ) ≤
      (5800 / 5799 : ℚ) * (65537 / 65536) * (414721 / 414720) *
        (44479210368001 / 44479210368000) - 1 - 1 / 65537 := by
    linarith [hs.trans hprod]
  rw [hsplit] at hUV
  have hscalar := mul_le_mul_of_nonneg_left hmass (by norm_num [C] : 0 ≤ C)
  have hFweight : w 65537 = 2 / (3 * 65537 - 2) := by norm_num [w]
  rw [hFweight] at hUV
  linarith [hUV, hWsum.trans hscalar, show (2 : ℚ) / (3 * 65537 - 2) +
    C * ((5800 / 5799) * (65537 / 65536) * (414721 / 414720) *
      (44479210368001 / 44479210368000) - 1 - 1 / 65537) ≤ 49 / 200000 by norm_num [C]]


end Erdos1052SizeEight.WeightedFiber

namespace Erdos1052SizeEight.FourthCertificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open Erdos1052SizeEight.PathEnvelope

theorem trial_of_prime {p : ℕ} (hp : p.Prime) (h : 2017 < p) :
    passesTrial p = true := by
  unfold passesTrial
  apply List.all_eq_true.mpr
  intro d hd
  have hsmall : trialDivisors.all (fun x => decide (2 ≤ x ∧ x ≤ 2017)) = true := by decide
  have hs : decide (2 ≤ d ∧ d ≤ 2017) = true := List.all_eq_true.mp hsmall d hd
  obtain ⟨hd2, hdl⟩ := of_decide_eq_true hs
  simp only [bne_iff_ne, ne_eq]
  intro hz
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with hs | hs <;> omega

private def children (p : ℕ) : List ℕ :=
  ([1, 3, 5, 7].map fun j => 2 ^ j * p - 1).filter passesTrial

private def cutoff (p : ℕ) : ℕ := 512 * p - 1

theorem path_eq (d p : ℕ) : pathWeight d p = weight children cutoff d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    simp only [pathWeight, weight, children, cutoff]
    have he : (children p).map (pathWeight d) =
        (children p).map (weight children cutoff d) := List.map_congr_left fun q _ => ih q
    exact congrArg (fun l => (1 + 1 / (p : ℚ)) * l.foldl max (generic (512 * p - 1))) he

theorem child_size (c : ℕ) (hc : 2 ≤ c) (p : ℕ) (hp : p ∈ children c) :
    2 * c ≤ p + 1 := by
  have hm := (List.mem_filter.mp hp).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hj1 : 1 ≤ j := by simp at hj; omega
  have hm : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
  have := Nat.mul_le_mul_right c hm
  omega

theorem cutoff_size (c : ℕ) (_ : 2 ≤ c) : 2 * c ≤ cutoff c + 1 := by
  unfold cutoff
  omega

theorem parent_mem_or_large {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    p ∈ children c ∨ cutoff c ≤ p := by
  by_cases hbig : cutoff c ≤ p
  · exact Or.inr hbig
  left
  have hcop : Nat.Coprime 2 c := by
    apply Nat.coprime_two_left.mpr
    rcases hc.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  obtain ⟨e, m, hodd, he⟩ := split_odd hp hp2 hcop hd
  have hm : m = 1 := by
    by_contra hn
    obtain ⟨r, k, hr, hr2, hm, hk⟩ := odd_prime_factor hodd hn
    have hrd : r ∣ p + 1 := ⟨2 * c * (2 ^ e * k), by rw [he, hm]; ring⟩
    have hrge := hother r hr hr2 hrd
    have hrm : r ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right _ hk
    have hlarge : 256 ≤ 2 ^ e * m := by
      have hh := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
      omega
    have hmul := Nat.mul_le_mul_left (2 * c) hlarge
    have hs : 2 * c * 256 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have heq : p + 1 = 2 * c * 2 ^ e := by simpa [hm] using he
  have he8 : e < 8 := by
    by_contra hn
    have hh : 2 ^ 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_left (2 * c) hh
    have hs : 2 * c * 2 ^ 8 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have hpgt : 2017 < p := by
    have hh := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
    omega
  refine List.mem_filter.mpr ⟨?_, trial_of_prime hp hpgt⟩
  have hpure : p = 2 ^ (e + 1) * c - 1 := by
    have hh : 2 ^ (e + 1) * c = 2 * c * 2 ^ e := by rw [pow_succ]; ring
    omega
  interval_cases e <;> norm_num at hpure heq
  · exact List.mem_map.mpr ⟨1, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨3, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨5, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨7, by simp, hpure.symm⟩
  · omega

theorem pruned_step {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * pathWeight 2 p ≤ pathWeight 2 c := by
  rw [path_eq, path_eq]
  have hcp := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
  have hpge : 2 ≤ p := by omega
  rcases parent_mem_or_large hc hcg hp hp2 hc3 hp3 hd hother with hm | hl
  · exact (mul_le_mul_of_nonneg_left
      (weight_antitone_succ child_size cutoff_size 1 hpge) (by positivity)).trans
      (weight_step_of_child hm)
  · exact (mul_le_mul_of_nonneg_left
      (weight_bounds child_size cutoff_size 2 hpge).2 (by positivity)).trans
      (weight_step_of_tail (by unfold cutoff; omega) hl)

private def capped (β : ℕ → ℚ) (p : ℕ) : ℚ :=
  if 3931 ≤ p then min (β p) (pathWeight 2 p) else β p

theorem capped_le (β : ℕ → ℚ) (p : ℕ) : capped β p ≤ β p := by
  unfold capped
  split <;> simp

theorem capped_bounds (β : ℕ → ℚ) {p : ℕ} (hp : 2 ≤ p)
    (hβ : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ generic p) :
    1 + 1 / (p : ℚ) ≤ capped β p ∧ capped β p ≤ generic p := by
  refine ⟨?_, (capped_le β p).trans hβ.2⟩
  unfold capped
  split
  · rw [le_min_iff, path_eq]
    exact ⟨hβ.1, (weight_bounds child_size cutoff_size 2 hp).1⟩
  · exact hβ.1

theorem capped_step {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1)
    (hβ : (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * capped β p ≤ capped β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  have hold := (mul_le_mul_of_nonneg_left (capped_le β p) hpos).trans hβ
  by_cases hcg : 3931 ≤ c
  · have hcp := two_mul_le hc hc2 hp hp2 hd
    have hpg : 3931 ≤ p := by omega
    have mod_three (n : ℕ) (hn : n.Prime) (hg : 3931 ≤ n)
        (h : 3 ∣ n + 1 → n = 5) : n % 3 = 1 := by
      have hneq : n ≠ 3 := by omega
      have hn3 : ¬ 3 ∣ n := fun hd =>
        hneq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hn).mp hd).symm
      have hn2 : ¬ 3 ∣ n + 1 := fun hd => by have he := h hd; omega
      omega
    have hpw : capped β p ≤ pathWeight 2 p := by simp [capped, hpg]
    have hs := pruned_step hc hcg hp hp2 (mod_three c hc hcg hc5) (mod_three p hp hpg hp5)
      hd (hother hcg)
    simpa [capped, hcg, le_min_iff] using
      And.intro hold ((mul_le_mul_of_nonneg_left hpw hpos).trans hs)
  · simpa [capped, hcg] using hold



end Erdos1052SizeEight.FourthCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.FourthCertificate

open Erdos1052SizeEight.WeightedFiber
open Erdos1052SizeEight.PathEnvelope

private def exponents (u : ℕ) : List ℕ :=
  if u % 3 != 1 then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]

private def leafCutoff (u : ℕ) : ℕ :=
  (if u % 3 != 1 then 4096 else 2048) * u

private theorem small_exponent {u k p : ℕ} (_hu : 3931 ≤ u) (_hu3 : u % 3 ≠ 0)
    (hk : 1 ≤ k) (he : p + 1 = 2 ^ k * u) (hm : (p + 1) % 3 = 2)
    (hcut : p + 1 < leafCutoff u) : k ∈ exponents u := by
  by_cases hu1 : u % 3 = 1
  · simp [exponents, hu1]
    have hk11 : k < 11 := by
      by_contra hn
      have hp : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
  · simp [exponents, hu1]
    have hk12 : k < 12 := by
      by_contra hn
      have hp : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega

theorem bounded_fiber {u : ℕ} (hu : 3931 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u) :
    ∏ p ∈ Q, pathWeight 2 p ≤ 1 + leafIncrement u := by
  classical
  let raw := (exponents u).map (fun j => 2 ^ j * u - 1)
  let H := raw.filter passesTrial
  have size (j : ℕ) (hj : j ∈ exponents u) : 1 ≤ j := by
    unfold exponents at hj
    split_ifs at hj <;> simp at hj <;> omega
  have hraw : raw.Nodup := by
    have hpow : Function.Injective (fun j : ℕ => 2 ^ j * u - 1) := by
      intro a b h
      change 2 ^ a * u - 1 = 2 ^ b * u - 1 at h
      have hm (j : ℕ) : 1 ≤ 2 ^ j * u := by
        have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact (by omega : 1 ≤ u).trans (Nat.le_mul_of_pos_left u hp)
      have heq : 2 ^ a * u = 2 ^ b * u := by
        have := hm a
        have := hm b
        omega
      exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) heq)
    apply List.Nodup.map hpow
    unfold exponents
    split <;> decide
  have hH : H.Nodup := hraw.filter _
  have hsize (p : ℕ) (hp : p ∈ Q ∪ H.toFinset) : 2 ≤ p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hQ p hp).1.two_le
    have hh := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (size j hj))
    omega
  have hX : 4 ≤ leafCutoff u := by unfold leafCutoff; split <;> omega
  have hmain := head_tail Q H.toFinset (pathWeight 2) (leafCutoff u) hX
    (fun p hp => by
      rw [path_eq]
      exact le_trans (by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity] : 1 ≤ 1 + 1 / (p : ℚ))
        (weight_bounds child_size cutoff_size 2 (hsize p hp)).1)
    (fun p hp => by
      rw [path_eq]
      exact (weight_bounds child_size cutoff_size 2 (hQ p hp).1.two_le).2)
    (fun p hp hsmall => by
      obtain ⟨hprime, hmod, k, hk, he⟩ := hQ p hp
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have hgt : 2017 < p := by omega
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨k, small_exponent hu hu3 hk he hmod hsmall, by omega⟩,
        trial_of_prime hprime hgt⟩)
    (fun p hp q hq hlt => by
      obtain ⟨_, hp3, j, _, he⟩ := hQ p hp
      obtain ⟨_, hq3, k, _, hf⟩ := hQ q hq
      exact spacing he hf hp3 hq3 hlt)
  rw [List.prod_toFinset _ hH] at hmain
  change _ ≤ 1 + ((H.map (pathWeight 2)).prod *
    (3 * (leafCutoff u : ℚ) / (3 * (leafCutoff u : ℚ) - 8)) - 1)
  linarith


end Erdos1052SizeEight.FourthCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.FourthCertificate

open Erdos1052SizeEight.WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def replacement (q u : ℕ) : ℚ :=
  if u = q ∨ u = 65537 ∨ u = 414721 then leafIncrement u
  else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

theorem small_fourth_budget {q : ℕ} (hlo : 3931 ≤ q) (hhi : q < 5800)
    (N U : Finset ℕ) (hN : N = {q, 65537, 414721, 44479210368001})
    (hprime : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, replacement q u ≤ 49 / 200000 := by
  classical
  have hq : q.Prime := hprime q (by rw [hN]; simp)
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hF : 65537 ∈ N := by rw [hN]; simp
  have hM : 414721 ∈ N := by rw [hN]; simp
  have hqF : q ≠ 65537 := by omega
  have hqM : q ≠ 414721 := by omega
  have hqL : q ≠ 44479210368001 := by omega
  have hq' : (3931 : ℚ) ≤ q := by exact_mod_cast hlo
  have hm (a : ℕ) (ha : a ∈ N) : q ≤ a := by
    simp only [hN, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  have nonnegLeaf (u : ℕ) (hu : u ∈ N) : 0 ≤ leafIncrement u := by
    have hbig := hlo.trans (hm u hu)
    have h3 : u % 3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime u hu)).mp
        (Nat.dvd_of_mod_eq_zero h)
      omega
    have h := bounded_fiber hbig h3 ∅ (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  let C : ℚ := 4 * (q : ℚ) / (3 * (q : ℚ) - 4)
  have hC : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hbound := weight_sum_le N U (replacement q) C hC hprime hU
    (fun u hu => by
      unfold replacement
      split
      · exact nonnegLeaf u hu
      · have hu' : (3931 : ℚ) ≤ u := by exact_mod_cast hlo.trans (hm u hu)
        split_ifs <;> exact div_nonneg (by norm_num) (by linarith))
    (fun u hu hn => by
      have hnot : ¬ (u = q ∨ u = 65537 ∨ u = 414721) := by
        intro h
        apply hn
        rw [hN]
        rcases h with rfl | rfl | rfl <;> simp
      have hge : q ≤ u := (hm u.minFac ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1)
        (Nat.minFac_dvd u))).trans (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
      rw [replacement, if_neg hnot]
      have h := xw_le (show 2 ≤ q by omega) hge
      convert h using 1 <;> unfold C <;> field_simp <;> ring)
  have hn0 : q ∉ ({65537, 414721, 44479210368001} : Finset ℕ) := by
    simp [hqF, hqM, hqL]
  have hn1 : 65537 ∉ ({414721, 44479210368001} : Finset ℕ) := by decide
  have hn2 : 414721 ∉ ({44479210368001} : Finset ℕ) := by decide
  rw [hN, Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
    Finset.sum_singleton, Finset.prod_insert hn0, Finset.prod_insert hn1,
    Finset.prod_insert hn2, Finset.prod_singleton, Finset.sum_insert hn0,
    Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton] at hbound
  have he : replacement q 44479210368001 = 4 / (3 * (44479210368001 : ℚ) - 4) := by
    simp [replacement, Ne.symm hqL]
  have hself : replacement q q = leafIncrement q := by simp [replacement]
  have hf' : replacement q 65537 = leafIncrement 65537 := by simp [replacement]
  have hm' : replacement q 414721 = leafIncrement 414721 := by simp [replacement]
  rw [he, hself, hf', hm'] at hbound
  have hbudget : ∑ u ∈ U, replacement q u ≤ budget q := by
    unfold budget compositeReciprocals support
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero]
    convert hbound using 1 <;> dsimp [C] <;> ring
  exact hbudget.trans (screen hlo hhi hodd (trial_of_prime hq (by omega))).le


end Erdos1052SizeEight.FourthCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.FourthCertificate

open Erdos1052SizeEight.WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem fourth_leaves {q : ℕ} (hlo : 3931 ≤ q) (N L : Finset ℕ)
    (hN : N = {q, 65537, 414721, 44479210368001})
    (hqF : q ≠ 65537) (hqM : q ≠ 414721) (hqL : q ≠ 44479210368001)
    (hp : ∀ p ∈ N, p.Prime)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ pathWeight 2 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - 49 / 200000) := by
  classical
  have hNge (p : ℕ) (hp : p ∈ N) : 3931 ≤ p := by
    simp only [hN, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  by_cases hhi : q < 5800
  swap
  · refine (Finset.prod_le_prod (fun p hp => (hβ p hp).1) (fun p hp => (hβ p hp).2)).trans ?_
    exact nleaf3 (fun p hm => ⟨hp p hm, (by decide : 2100 ≤ 3931).trans (hNge p hm)⟩)
      (49 / 200000) (by norm_num)
      (fun U hU => high_fourth_budget q (by omega) N U hN hqF hqM hqL hp hU) L hL
  let oddPart (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  have hfact (p : ℕ) (hp : p ∈ L) :
      1 ≤ (p + 1).factorization 2 ∧ p + 1 = 2 ^ (p + 1).factorization 2 * oddPart p :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hL p hp).1,
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm⟩
  let U := L.image oddPart
  have hU (u : ℕ) (hu : u ∈ U) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have h0 : p + 1 ≠ 0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 h0).ne', (hL p hp).2.2.1, fun r hr hd => ?_⟩
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two h0
    have hr2 : r ≠ 2 := by rintro rfl; exact hodd hd
    exact (hL p hp).2.2.2 r hr hr2 (hd.trans (Nat.ordCompl_dvd (p + 1) 2))
  have hUge (u : ℕ) (hu : u ∈ U) : 3931 ≤ u :=
    (hNge _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have hU3 (u : ℕ) (hu : u ∈ U) : u % 3 ≠ 0 := by
    intro h
    have hmem := (hU u hu).2.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hs := hNge 3 hmem
    omega
  apply of_fibers L oddPart β (replacement q) (49 / 200000)
    (fun p hp => (hβ p hp).1) _ _ (small_fourth_budget hlo hhi N U hN hp hU) (by norm_num)
  · intro u hu
    have hge : (3931 : ℚ) ≤ u := by exact_mod_cast hUge u hu
    unfold replacement
    split
    · have hh := bounded_fiber (hUge u hu) (hU3 u hu) ∅ (by simp)
      simp only [Finset.prod_empty] at hh
      linarith
    · split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  · intro u hu
    have hF (p : ℕ) (hp : p ∈ L.filter (fun p => oddPart p = u)) :
        p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u := by
      obtain ⟨hpL, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk, hf⟩ := hfact p hpL
      exact ⟨hLprime p hpL, (hL p hpL).2.1, _, hk, he ▸ hf⟩
    unfold replacement
    split
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1) (fun p hp => ?_)).trans
        (bounded_fiber (hUge u hu) (hU3 u hu) _ hF)
      obtain ⟨_, _, k, hk, he⟩ := hF p hp
      have hg := hUge u hu
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      exact hβpath p (Finset.mem_filter.mp hp).1 (by omega)
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1)
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).2)).trans ?_
      exact fiber3 ((by decide : 3 ≤ 3931).trans (hUge u hu)) (hU3 u hu) _
        (fun p hp => (hF p hp).2)


end Erdos1052SizeEight.FourthCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem masterWeighted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine hD _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


end Erdos1052SizeEight.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open Erdos1052SizeEight.TerminalBounds

theorem node_out_weights {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 3151 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    ∃ β : ℕ → ℚ,
      (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) ∧
      (1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) ∧ 1 ≤ β 8191 ∧
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
        ((1 + 1 / (2097 * 2100)) * (1 / (1 - 49 / 200000))) < 2 := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 3151).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) else
      if p = 5 then 6 / 5 * (20 / 19 * (37658 / 37656)) else
      if p = 19 then 20 / 19 * (37658 / 37656) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (2029568 / 2029566)) else
      if p = 991 then 992 / 991 * (2029568 / 2029566) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (37658 / 37656)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (37658 / 37656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (2029568 / 2029566)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (2029568 / 2029566) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine ⟨β, hB, ?_, ?_, ?_, ?_⟩
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 37657 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 37657 + 1 ≤ 2 * 19 * 991) (fun r hr hr2 hr19 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 991 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          rcases hcat r hrP (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
          · have he := T31 p hp hrd
            norm_num [he] at hd
          · have he := T223 p hp hrd
            norm_num [he] at hd
        ) (fun e he => (by decide : 37657 ≤ 67753).trans
          (pure_parent_19 (hP p hp).1
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => h607 (heq ▸ hp)) he))
      rw [b19]
      exact step_ge (t := 37657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 2029567 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 991) hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 2029567 + 1 ≤ 2 * 991 * 1783) (fun r hr hr2 hr991 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 1783 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          have hc := hcat r hrP (by omega)
          omega) (fun e he => pure_parent_991 (hP p hp).1 (fun h => h7927 (h ▸ hp)) he)
      rw [b991]
      exact step_ge (t := 2029567) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

end Erdos1052SizeEight.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open Erdos1052SizeEight.PathEnvelope
open Erdos1052SizeEight.FourthCertificate hiding generic

theorem node_out_fourth {m K K' q : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hshape : N = {q, 65537, 414721, 44479210368001})
    (hlo : 3931 ≤ q) (hqF : q ≠ 65537) (hqM : q ≠ 414721) (hqL : q ≠ 44479210368001)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  have hNge (p : ℕ) (hp : p ∈ N) : 3931 ≤ p := by
    simp only [hshape, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  obtain ⟨β, hb, hs, hm0, h8191, hfin⟩ := node_out_weights hP hN hK hKr hKK1
    (fun p hp => (by decide : 3151 ≤ 3931).trans (hNge p hp))
    E hm T3 T5 hcat m3 m5 m7 m19 m31 h223 h991 h1783 h607 h7927
  let γ := capped β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    capped_bounds β (hP p hp).1.two_le (hb p hp)
  have gsmall : γ 3 = β 3 ∧ γ 7 = β 7 ∧ γ 31 = β 31 ∧ γ 127 = β 127 := by
    norm_num [γ, capped]
  have g8191 : 1 ≤ γ 8191 := by
    have hl := (weight_bounds child_size cutoff_size 2 (by decide : 2 ≤ 8191)).1
    have h1 : (1 : ℚ) ≤ 1 + 1 / 8191 := by norm_num
    dsimp [γ]
    rw [capped, if_pos (by decide), le_min_iff, path_eq]
    exact ⟨h8191, h1.trans hl⟩
  refine masterWeighted hP hN hK hKr
    (fun p hp => (by decide : 2100 ≤ 3931).trans (hNge p hp))
    (49 / 200000) (by norm_num) E hm T3 γ ?_ hg ?_ ?_ g8191 ?_
  · intro L hLP hL
    refine fourth_leaves hlo N L hshape hqF hqM hqL
      (fun p hp => (hN p hp).1) (fun p hp => (hP p (hLP hp)).1) hL γ ?_ ?_
    · intro p hp
      have hg' := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hg'.1, hg'.2⟩
    · intro p _ hpg
      simp [γ, capped, hpg]
  · intro p hp c hc hd hmin _
    have hold : (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      by_cases he : β c = generic c
      · rw [he]
        exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
          (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
      · exact hs p hp c hc hd hmin he
    exact capped_step (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2 hd hold
      (T3 p hp) (T3 c hc) (fun hcge r hr hr2 hrd => by
        by_cases hrN : r ∈ N
        · exact hNge r hrN
        · exact hcge.trans (hmin r hr hr2 hrN hrd))
  · rcases gsmall with ⟨a,b,c,d⟩
    simpa only [a,b,c,d] using hm0
  · rcases gsmall with ⟨a,b,c,d⟩
    rw [a,b,c,d]
    have hbase : (0 : ℚ) ≤ 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) := by
      obtain ⟨h3,h7,h31,h127⟩ := hm0
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (capped_le β 8191) (by norm_num)) hbase) (by norm_num)) hfin


end Erdos1052SizeEight.WeightedFiber

namespace Erdos1052SizeEight.HigherCertificate

open FourthCertificate

/-- Each pair gives an integer lower bound on scaled reciprocal cost and an
upper bound on the scaled leaf increment. -/
private def pairs5 : List (ℕ × ℕ) :=
  [(33348, 8619), (33400, 16806), (33433, 17998), (33507, 39908),
   (41010, 46322), (43470, 49652), (44397, 52530), (55205, 64949),
   (61865, 65323), (63275, 72124), (65002, 76109), (80554, 78831),
   (84217, 84452), (91726, 92175), (95292, 99205), (96955, 119838),
   (122189, 129535), (135062, 156348), (146327, 175561), (202265, 192265)]

private def pairs6 : List (ℕ × ℕ) :=
  [(33350, 8619), (33401, 16806), (33434, 17998), (33508, 39908),
   (41012, 46322), (43472, 49652), (44399, 52530), (55208, 64949),
   (61869, 65323), (63279, 72124), (65006, 76109), (80560, 78831),
   (84224, 84452), (91734, 92175), (95301, 99205), (96964, 119838),
   (122204, 129535), (135080, 156348), (146348, 175561)]

private def scale : ℕ := 1000000000

private def covered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if passesTrial p then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (leafIncrement p ≤ (w : ℚ) / scale)
  else true

private def screenChunk (pairs : List (ℕ × ℕ)) (k first block : ℕ) : Bool :=
  (List.range 32).all fun i => covered pairs k (first + 2 * (32 * block + i))

theorem of_chunk {pairs : List (ℕ × ℕ)} {k first blocks p : ℕ}
    (hchunks : ∀ j < blocks, screenChunk pairs k first j = true)
    (hfirst : first ≤ p) (hlast : p < first + 64 * blocks)
    (hodd : p % 2 = 1) (hbase : first % 2 = 1)
    (htrial : passesTrial p = true) :
    ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      leafIncrement p ≤ (pair.2 : ℚ) / scale := by
  let i := (p - first) / 2
  let j := i / 32
  let s := i % 32
  have hp : p = first + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < blocks := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp (hchunks j hj) s (List.mem_range.mpr hs)
  change covered pairs k (first + 2 * (32 * j + s)) = true at hh
  rw [← hp] at hh
  simpa [covered, htrial, List.any_eq_true] using hh

/-- The integer ceiling of the uniform bound for all remaining large primes. -/
private def tail (rem n : ℕ) : ℕ :=
  min ((n * (4 * scale) + 89995) / 89996)
    ((120000 * (rem + n) + 89995) / 89996)

private def maxScore (pairs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, rem =>
    pairs.foldl (fun best (c,w) =>
      if c ≤ rem then max best (w + maxScore pairs n (rem - c)) else best) (tail rem (n + 1))

set_option maxRecDepth 100000 in
theorem maxScore5 : maxScore pairs5 2 220732 + 4106 = 255776 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem maxScore6 : maxScore pairs6 3 194240 + 4106 = 244200 := by
  decide +kernel

end Erdos1052SizeEight.HigherCertificate

namespace Erdos1052SizeEight.HigherCertificate

open FourthCertificate

private def precision : ℕ := 100000000000000000000

private def divUp (n d : ℕ) : ℕ := (n + d - 1) / d

theorem le_divUp_mul (n d : ℕ) (hd : 0 < d) : n ≤ divUp n d * d := by
  unfold divUp
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

theorem le_divUp (n d : ℕ) (hd : 0 < d) : (n : ℚ) / d ≤ divUp n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast le_divUp_mul n d hd

private def roundedGeneric (p : ℕ) : ℕ := precision + divUp (2 * precision) (p-1)

private def roundedPath : ℕ → ℕ → ℕ
  | 0, p => roundedGeneric p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (roundedPath depth)
    divUp ((p + 1) * bounds.foldl max (roundedGeneric (512 * p - 1))) p

private def roundedProduct (l : List ℕ) : ℕ :=
  l.foldl (fun a b => divUp (a*b) precision) precision

private def roundedLeaf (u : ℕ) : ℕ :=
  let evenStart := u % 3 != 1
  let powers := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let candidates := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  divUp (3 * cutoff * roundedProduct (candidates.map (roundedPath 2))) (3 * cutoff - 8) -
    precision

theorem generic_round {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * generic p ≤ roundedGeneric p := by
  have hdiv := le_divUp (2 * precision) (p-1) (by omega)
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have he : (precision : ℚ) * generic p = precision + (2 * (precision : ℚ)) / ((p : ℚ) - 1) := by
    unfold generic
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hd]
    ring
  rw [he, roundedGeneric, Nat.cast_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hdiv
  linarith

theorem fold_max_round (l : List ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ) (b : ℕ)
    (hab : (precision : ℚ) * a ≤ b)
    (hf : ∀ p ∈ l, (precision : ℚ) * f p ≤ g p) :
    (precision : ℚ) * (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons p l ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
      exact max_le_max hab (hf p (by simp))
    · exact fun q hq => hf q (List.mem_cons_of_mem _ hq)

theorem rounded_path (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * pathWeight d p ≤ roundedPath d p := by
  induction d generalizing p with
  | zero => exact generic_round hp
  | succ d ih =>
    let L := (([1,3,5,7].map fun j => 2 ^ j * p - 1).filter passesTrial)
    let A := (L.map (pathWeight d)).foldl max (generic (512*p-1))
    let B := (L.map (roundedPath d)).foldl max (roundedGeneric (512*p-1))
    change (precision : ℚ) * ((1 + 1 / (p : ℚ)) * A) ≤ divUp ((p+1)*B) p
    have hB : (precision : ℚ) * A ≤ B :=
      fold_max_round L _ _ _ _ (generic_round (by omega)) (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
        have hj' : 1 ≤ j := by simp at hj; omega
        have hh := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        exact ih (by omega))
    have hq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hdiv := le_divUp ((p+1)*B) p (by omega)
    push_cast at hdiv
    have he : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / p := by
      field_simp
    rw [he]
    calc
      _ = (((p : ℚ) + 1) / p) * ((precision : ℚ) * A) := by ring
      _ ≤ (((p : ℚ) + 1) / p) * (B : ℚ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact hdiv

theorem rounded_product_aux (L : List ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ) (b : ℕ)
    (ha : 0 ≤ a) (hab : (precision : ℚ) * a ≤ b)
    (hf : ∀ p ∈ L, 0 ≤ f p ∧ (precision : ℚ) * f p ≤ g p) :
    (precision : ℚ) * (a * (L.map f).prod) ≤
      (L.map g).foldl (fun a b => divUp (a*b) precision) b := by
  induction L generalizing a b with
  | nil => simpa using hab
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← mul_assoc a]
    obtain ⟨hfn,hfr⟩ := hf p (by simp)
    apply ih (a * f p) (divUp (b * g p) precision) (mul_nonneg ha hfn) _ (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    have hdiv := le_divUp (b * g p) precision (by decide)
    push_cast at hdiv
    refine le_trans ?_ hdiv
    have hprec : 0 < (precision : ℚ) := by decide
    apply (le_div_iff₀ hprec).mpr
    calc
      _ = ((precision : ℚ) * a) * ((precision : ℚ) * f p) := by ring
      _ ≤ _ := mul_le_mul hab hfr (by positivity) (by positivity)

theorem rounded_leaf {u : ℕ} (hu : 2 ≤ u) :
    (precision : ℚ) * leafIncrement u ≤ roundedLeaf u := by
  let evenStart := u % 3 != 1
  let powers : List ℕ := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let L := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  let A := (L.map (pathWeight 2)).prod
  let B := roundedProduct (L.map (roundedPath 2))
  change (precision : ℚ) * (A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) - 1) ≤
    (divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ)
  have hc : 8 < 3 * cutoff := by dsimp [cutoff]; split <;> omega
  have hcq : (8 : ℚ) < 3 * cutoff := by exact_mod_cast hc
  have hB : (precision : ℚ) * A ≤ B := by
    have h := rounded_product_aux L (pathWeight 2) (roundedPath 2) 1 precision
      zero_le_one (by simp) (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
        have hj' : 1 ≤ j := by
          dsimp [powers] at hj
          split_ifs at hj <;> simp at hj <;> omega
        have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        have hp : 2 ≤ 2 ^ j * u - 1 := by omega
        have hn := (PathEnvelope.weight_bounds child_size cutoff_size 2 hp).1
        rw [← path_eq] at hn
        exact ⟨(by positivity : (0 : ℚ) ≤ 1 + 1 / ((2 ^ j * u - 1 : ℕ) : ℚ)).trans hn,
          rounded_path 2 hp⟩)
    simpa [A, B, roundedProduct] using h
  have hdiv := le_divUp (3 * cutoff * B) (3 * cutoff - 8) (by omega)
  push_cast [Nat.cast_sub (by omega : 8 ≤ 3 * cutoff)] at hdiv
  have hM : (precision : ℚ) * A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) ≤
      divUp (3 * cutoff * B) (3 * cutoff - 8) := by
    apply le_trans (mul_le_mul_of_nonneg_right hB (div_nonneg (by positivity) (by linarith)))
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hsub := Nat.sub_le_iff_le_add.mp (le_rfl (a := divUp (3 * cutoff * B) (3 * cutoff - 8) - precision))
  have hsub' : (divUp (3 * cutoff * B) (3 * cutoff - 8) : ℚ) ≤
      ((divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ) : ℚ) + precision := by
    exact_mod_cast hsub
  linarith


end Erdos1052SizeEight.HigherCertificate

namespace Erdos1052SizeEight.HigherCertificate

open FourthCertificate

private def roundedCovered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if p < 30000 ∧ passesTrial p = true then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (scale * roundedLeaf p ≤ precision * w)
  else true

private def roundedChunk (pairs : List (ℕ × ℕ)) (k first block : ℕ) : Bool :=
  (List.range 32).all fun i => roundedCovered pairs k (first + 2 * (32 * block + i))

theorem of_rounded_chunk {pairs : List (ℕ × ℕ)} {k first blocks p : ℕ}
    (hchunks : ∀ j < blocks, roundedChunk pairs k first j = true)
    (hp2 : 2 ≤ p) (hfirst : first ≤ p) (hlast : p < first + 64 * blocks)
    (hodd : p % 2 = 1) (hbase : first % 2 = 1) (hhi : p < 30000)
    (htrial : passesTrial p = true) :
    ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      leafIncrement p ≤ (pair.2 : ℚ) / scale := by
  let i := (p - first) / 2
  let j := i / 32
  let s := i % 32
  have hp : p = first + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < blocks := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp (hchunks j hj) s (List.mem_range.mpr hs)
  change roundedCovered pairs k (first + 2 * (32 * j + s)) = true at hh
  rw [← hp] at hh
  have hh' : ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      scale * roundedLeaf p ≤ precision * pair.2 := by
    simpa [roundedCovered, hhi, htrial, List.any_eq_true] using hh
  obtain ⟨pair, hm, hc, hw⟩ := hh'
  refine ⟨pair, hm, hc, ?_⟩
  have hw' : (scale : ℚ) * roundedLeaf p ≤ (precision : ℚ) * pair.2 := by exact_mod_cast hw
  have hr := mul_le_mul_of_nonneg_left (rounded_leaf hp2) (show 0 ≤ (scale : ℚ) by positivity)
  apply (le_div_iff₀ (by decide : 0 < (scale : ℚ))).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (precision : ℚ) by decide)
  calc
    _ = (scale : ℚ) * ((precision : ℚ) * leafIncrement p) := by ring
    _ ≤ _ := hr.trans hw'

end Erdos1052SizeEight.HigherCertificate

namespace Erdos1052SizeEight.SimplePath

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open Erdos1052SizeEight.PathEnvelope

private def trialDivisors : List ℕ := 181 :: 233 :: FourthCertificate.trialDivisors

private def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

theorem trial_of_prime {p : ℕ} (hp : p.Prime) (h : 2017 < p) :
    passesTrial p = true := by
  unfold passesTrial
  apply List.all_eq_true.mpr
  intro d hd
  have hsmall : trialDivisors.all (fun x => decide (2 ≤ x ∧ x ≤ 2017)) = true := by decide
  have hs : decide (2 ≤ d ∧ d ≤ 2017) = true := List.all_eq_true.mp hsmall d hd
  obtain ⟨hd2, hdl⟩ := of_decide_eq_true hs
  simp only [bne_iff_ne, ne_eq]
  intro hz
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with hs | hs <;> omega

private def children (p : ℕ) : List ℕ :=
  ([1, 3, 5, 7].map fun j => 2 ^ j * p - 1).filter passesTrial

private def cutoff (p : ℕ) : ℕ := 512 * p - 1

private def pathWeight (d p : ℕ) : ℚ := weight children cutoff d p

theorem path_eq (d p : ℕ) : pathWeight d p = weight children cutoff d p := rfl

theorem child_size (c : ℕ) (hc : 2 ≤ c) (p : ℕ) (hp : p ∈ children c) :
    2 * c ≤ p + 1 := by
  have hm := (List.mem_filter.mp hp).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hj1 : 1 ≤ j := by simp at hj; omega
  have hm : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
  have := Nat.mul_le_mul_right c hm
  omega

theorem cutoff_size (c : ℕ) (_ : 2 ≤ c) : 2 * c ≤ cutoff c + 1 := by
  unfold cutoff
  omega

theorem parent_mem_or_large {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    p ∈ children c ∨ cutoff c ≤ p := by
  by_cases hbig : cutoff c ≤ p
  · exact Or.inr hbig
  left
  have hcop : Nat.Coprime 2 c := by
    apply Nat.coprime_two_left.mpr
    rcases hc.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  obtain ⟨e, m, hodd, he⟩ := split_odd hp hp2 hcop hd
  have hm : m = 1 := by
    by_contra hn
    obtain ⟨r, k, hr, hr2, hm, hk⟩ := odd_prime_factor hodd hn
    have hrd : r ∣ p + 1 := ⟨2 * c * (2 ^ e * k), by rw [he, hm]; ring⟩
    have hrge := hother r hr hr2 hrd
    have hrm : r ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right _ hk
    have hlarge : 256 ≤ 2 ^ e * m := by
      have hh := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
      omega
    have hmul := Nat.mul_le_mul_left (2 * c) hlarge
    have hs : 2 * c * 256 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have heq : p + 1 = 2 * c * 2 ^ e := by simpa [hm] using he
  have he8 : e < 8 := by
    by_contra hn
    have hh : 2 ^ 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_left (2 * c) hh
    have hs : 2 * c * 2 ^ 8 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have hpgt : 2017 < p := by
    have hh := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
    omega
  refine List.mem_filter.mpr ⟨?_, trial_of_prime hp hpgt⟩
  have hpure : p = 2 ^ (e + 1) * c - 1 := by
    have hh : 2 ^ (e + 1) * c = 2 * c * 2 ^ e := by rw [pow_succ]; ring
    omega
  interval_cases e <;> norm_num at hpure heq
  · exact List.mem_map.mpr ⟨1, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨3, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨5, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨7, by simp, hpure.symm⟩
  · omega

theorem pruned_step {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * pathWeight 2 p ≤ pathWeight 2 c := by
  rw [path_eq, path_eq]
  have hcp := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
  have hpge : 2 ≤ p := by omega
  rcases parent_mem_or_large hc hcg hp hp2 hc3 hp3 hd hother with hm | hl
  · exact (mul_le_mul_of_nonneg_left
      (weight_antitone_succ child_size cutoff_size 1 hpge) (by positivity)).trans
      (weight_step_of_child hm)
  · exact (mul_le_mul_of_nonneg_left
      (weight_bounds child_size cutoff_size 2 hpge).2 (by positivity)).trans
      (weight_step_of_tail (by unfold cutoff; omega) hl)

private def capped (β : ℕ → ℚ) (p : ℕ) : ℚ :=
  if 3931 ≤ p then min (β p) (pathWeight 2 p) else β p

theorem capped_le (β : ℕ → ℚ) (p : ℕ) : capped β p ≤ β p := by
  unfold capped
  split <;> simp

theorem capped_bounds (β : ℕ → ℚ) {p : ℕ} (hp : 2 ≤ p)
    (hβ : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ generic p) :
    1 + 1 / (p : ℚ) ≤ capped β p ∧ capped β p ≤ generic p := by
  refine ⟨?_, (capped_le β p).trans hβ.2⟩
  unfold capped
  split
  · rw [le_min_iff, path_eq]
    exact ⟨hβ.1, (weight_bounds child_size cutoff_size 2 hp).1⟩
  · exact hβ.1

theorem capped_step_of {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1)
    (hold : (1 + 1 / (c : ℚ)) * capped β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * capped β p ≤ capped β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  by_cases hcg : 3931 ≤ c
  · have hcp := two_mul_le hc hc2 hp hp2 hd
    have hpg : 3931 ≤ p := by omega
    have mod_three (n : ℕ) (hn : n.Prime) (hg : 3931 ≤ n)
        (h : 3 ∣ n + 1 → n = 5) : n % 3 = 1 := by
      have hneq : n ≠ 3 := by omega
      have hn3 : ¬ 3 ∣ n := fun hd =>
        hneq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hn).mp hd).symm
      have hn2 : ¬ 3 ∣ n + 1 := fun hd => by have he := h hd; omega
      omega
    have hpw : capped β p ≤ pathWeight 2 p := by simp [capped, hpg]
    have hs := pruned_step hc hcg hp hp2 (mod_three c hc hcg hc5) (mod_three p hp hpg hp5)
      hd (hother hcg)
    simpa [capped, hcg, le_min_iff] using
      And.intro hold ((mul_le_mul_of_nonneg_left hpw hpos).trans hs)
  · simpa [capped, hcg] using hold

theorem children_subset (p : ℕ) : ∀ c ∈ children p, c ∈ FourthCertificate.children p := by
  intro c hc
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨hm, by
    change passesTrial c = true at hp
    simp only [passesTrial, trialDivisors, List.all_cons, Bool.and_eq_true] at hp
    exact hp.2.2⟩

theorem path_le_old (d p : ℕ) : pathWeight d p ≤ FourthCertificate.pathWeight d p := by
  rw [path_eq, FourthCertificate.path_eq]
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    simp only [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine fold_max_le (init_le_fold_max _ _) ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (ih i).trans (mem_le_fold_max (List.mem_map.mpr
      ⟨i, children_subset p i hi, rfl⟩) _)


end Erdos1052SizeEight.SimplePath

namespace Erdos1052SizeEight.SimpleLeafResidues

private def scale : ℕ := 3 * 2 ^ 40

/-- Whether the affine expression can represent a large prime in this residue class. -/
private def admissible (r a b : ℕ) : Bool :=
  [3, 5, 7].all fun d => ((a * r) % d + d - b % d) % d != 0

/-- Scaled sum of reciprocal coefficients along the heaviest possible path. -/
private def pathCoeff (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => 2 * scale / a
  | d + 1, a, b =>
    scale / a +
      [1, 3, 5, 7].foldl (fun best e =>
        let a' := 2 ^ e * a
        let b' := 2 ^ e * b + 1
        if admissible r a' b' then max best (pathCoeff r d a' b') else best)
        (scale / (256 * a))

private def leafCoeff (r : ℕ) : ℕ :=
  let startsOdd := r % 3 == 1
  let powers := if startsOdd then [1, 3, 5, 7, 9] else [2, 4, 6, 8, 10]
  let tail := if startsOdd then 2048 else 4096
  (((powers.filter fun e => admissible r (2 ^ e) 1).map fun e => pathCoeff r 3 (2 ^ e) 1).sum) +
    8 * scale / (3 * tail)

private def checked (r : ℕ) : Bool :=
  (r % 3 == 0) || (r % 5 == 0) || (r % 7 == 0) ||
    decide (10000 * leafCoeff r ≤ 12523 * scale)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem check_range : (List.range 105).all checked = true := by
  decide +kernel

theorem coefficient_bound {r : ℕ} (hr : r < 105) (h3 : r % 3 ≠ 0)
    (h5 : r % 5 ≠ 0) (h7 : r % 7 ≠ 0) :
    10000 * leafCoeff r ≤ 12523 * scale := by
  have h := List.all_eq_true.mp check_range r (List.mem_range.mpr hr)
  simpa [checked, h3, h5, h7] using h

theorem affine_mod {p a b u d : ℕ} (he : p + b = a * u) (hd : 0 < d) (hd105 : d ∣ 105) :
    p % d = ((a * (u % 105)) % d + d - b % d) % d := by
  have hprod : (a * (u % 105)) % d = (a * u) % d := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hd105, ← Nat.mul_mod]
  rw [hprod, ← he, Nat.add_mod]
  have hp := Nat.mod_lt p hd
  have hb := Nat.mod_lt b hd
  by_cases h : p % d + b % d < d
  · rw [Nat.mod_eq_of_lt h, show p % d + b % d + d - b % d = p % d + d by omega]
    rw [Nat.add_mod_right, Nat.mod_mod]
  · have hs : p % d + b % d - d < d := by omega
    rw [Nat.mod_eq_sub_mod (by omega : d ≤ p % d + b % d), Nat.mod_eq_of_lt hs]
    rw [show p % d + b % d - d + d - b % d = p % d by omega, Nat.mod_mod]

theorem affine_admissible {p a b u : ℕ} (he : p + b = a * u)
    (hp : p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0) :
    admissible (u % 105) a b = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have hd' : d = 3 ∨ d = 5 ∨ d = 7 := by simpa using hd
  obtain ⟨hpos, hdvd, hnonzero⟩ : 0 < d ∧ d ∣ 105 ∧ p % d ≠ 0 := by
    rcases hd' with rfl | rfl | rfl
    · exact ⟨by decide, by decide, hp.1⟩
    · exact ⟨by decide, by decide, hp.2.1⟩
    · exact ⟨by decide, by decide, hp.2.2⟩
  apply bne_iff_ne.mpr
  rwa [← affine_mod he hpos hdvd]



end Erdos1052SizeEight.SimpleLeafResidues

open scoped BigOperators

namespace Erdos1052SizeEight.LossBudget

/-- In reciprocal coordinates, the loss of a product is bounded by the sum of the losses. -/
private def loss (x : ℚ) : ℚ := 1 - x⁻¹

theorem mono {x y : ℚ} (hx : 0 < x) (hxy : x ≤ y) : loss x ≤ loss y := by
  unfold loss
  simpa [one_div] using sub_le_sub_left (one_div_le_one_div_of_le hx hxy) 1

theorem nonneg {x : ℚ} (hx : 1 ≤ x) : 0 ≤ loss x := by
  have h := mono (show 0 < (1 : ℚ) by norm_num) hx
  simpa [loss] using h

theorem mul_le (x y : ℚ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    loss (x * y) ≤ loss x + loss y := by
  have h : loss (x * y) = loss x + loss y - loss x * loss y := by
    simp only [loss, mul_inv]
    ring
  rw [h]
  exact sub_le_self _ (mul_nonneg (nonneg hx) (nonneg hy))

theorem prod_le {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : loss (∏ i ∈ s, f i) ≤ ∑ i ∈ s, loss (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hprod : 1 ≤ ∏ i ∈ s, f i := by
      simpa using (Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℚ))
        (fun _ _ => zero_le_one) hfs)
    exact (mul_le _ _ (hf a (Finset.mem_insert_self _ _)) hprod).trans
      (add_le_add (le_refl _) (ih hfs))

theorem excess_le {x t : ℚ} (hx : 1 ≤ x) (ht : t < 1)
    (hxt : loss x ≤ t) : x - 1 ≤ t / (1 - t) := by
  have hx0 : 0 < x := by linarith
  have hh : loss x * x = x - 1 := by
    unfold loss
    rw [sub_mul, one_mul, inv_mul_cancel₀ hx0.ne']
  have h := mul_le_mul_of_nonneg_right hxt hx0.le
  rw [hh] at h
  apply (le_div_iff₀ (by linarith : 0 < 1 - t)).2
  nlinarith only [h]

theorem generic_loss {p : ℚ} (hp : 1 < p) :
    loss ((p + 1) / (p - 1)) = 2 / (p + 1) := by
  unfold loss
  have hh : p + 1 ≠ 0 := by linarith
  rw [inv_div]
  field_simp
  ring

theorem atom_loss {p : ℚ} (hp : 0 < p) :
    loss (1 + 1 / p) = 1 / (p + 1) := by
  have h₁ : p ≠ 0 := hp.ne'
  have h₂ : p + 1 ≠ 0 := by linarith
  unfold loss
  have h : 1 + 1 / p = (p + 1) / p := by field_simp
  rw [h, inv_div]
  field_simp
  ring

theorem affine_lower {p a b u : ℕ} (h : p + b = a * u) (hb : b < a) :
    (a : ℚ) * ((u : ℚ) - 1) ≤ (p : ℚ) + 1 := by
  have h' : (p : ℚ) + b = (a : ℚ) * u := by exact_mod_cast h
  have hb' : (b : ℚ) < a := by exact_mod_cast hb
  nlinarith only [h', hb']


end Erdos1052SizeEight.LossBudget

namespace Erdos1052SizeEight.SimpleResiduePath

open Erdos1052SizeEight.PathEnvelope
open Erdos1052SizeEight.LossBudget
open Erdos1052SizeEight.SimpleLeafResidues

private def affineChildren (r a b : ℕ) : List ℕ :=
  [1, 3, 5, 7].filter fun j => admissible r (2 ^ j * a) (2 ^ j * b + 1)

private def coefficient (r : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, a, _ => 2 / (a : ℚ)
  | d + 1, a, b =>
    let xs := (affineChildren r a b).map fun j => coefficient r d (2 ^ j * a) (2 ^ j * b + 1)
    1 / (a : ℚ) + xs.foldl max (1 / (256 * (a : ℚ)))

theorem loss_fold_max_le (L : List ℚ) (x t : ℚ)
    (hx : loss x ≤ t) (hL : ∀ y ∈ L, loss y ≤ t) :
    loss (L.foldl max x) ≤ t := by
  induction L generalizing x with
  | nil => exact hx
  | cons a L ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rcases le_total a x with h | h
    · rwa [max_eq_left h]
    · rw [max_eq_right h]
      exact hL a (by simp)

theorem child_coordinates {p a b u j : ℕ} (hp : 2 ≤ p) (he : p + b = a * u)
    (hb : b < a) (hj : 1 ≤ j) :
    (2 ^ j * p - 1) + (2 ^ j * b + 1) = (2 ^ j * a) * u ∧
      2 ^ j * b + 1 < 2 ^ j * a := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hpos : 1 ≤ 2 ^ j * p := Nat.one_le_two_pow.trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < p))
  have hsub := Nat.sub_add_cancel hpos
  constructor
  · calc
      _ = ((2 ^ j * p - 1) + 1) + 2 ^ j * b := by ac_rfl
      _ = 2 ^ j * (p + b) := by rw [hsub, Nat.mul_add]
      _ = _ := by rw [he, Nat.mul_assoc]
  · have hmono := Nat.mul_le_mul_left (2 ^ j) (Nat.succ_le_of_lt hb)
    rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one] at hmono
    omega

theorem coordinate_floor {p a b u : ℕ} (he : p + b = a * u) (hb : b < a) :
    (a : ℚ) * ((u : ℚ) - 1) ≤ p := by
  have he' : (p : ℚ) + b = (a : ℚ) * u := by exact_mod_cast he
  have hb' : (b : ℚ) ≤ a := by exact_mod_cast hb.le
  nlinarith only [he', hb']

theorem trials_admissible {p a b u : ℕ} (he : p + b = a * u)
    (hp : SimplePath.passesTrial p = true) : admissible (u % 105) a b = true := by
  apply affine_admissible he
  exact ⟨bne_iff_ne.mp (List.all_eq_true.mp hp 3 (by decide)),
    bne_iff_ne.mp (List.all_eq_true.mp hp 5 (by decide)),
    bne_iff_ne.mp (List.all_eq_true.mp hp 7 (by decide))⟩

set_option maxHeartbeats 350000 in
theorem loss_path_bound (d : ℕ) {p a b u : ℕ} (hu : 2 ≤ u) (hp : 2 ≤ p)
    (ha : 0 < a) (hb : b < a) (he : p + b = a * u) :
    loss (SimplePath.pathWeight d p) ≤ coefficient (u % 105) d a b / ((u : ℚ) - 1) := by
  induction d generalizing p a b with
  | zero =>
    have hq : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have hden : 0 < (a : ℚ) * ((u : ℚ) - 1) := by
      have hU : (1 : ℚ) < u := by exact_mod_cast (show 1 < u by omega)
      exact mul_pos (by exact_mod_cast ha) (by linarith)
    change loss (generic p) ≤ (2 / (a : ℚ)) / ((u : ℚ) - 1)
    rw [generic, generic_loss hq, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) hden (affine_lower he hb)
  | succ d ih =>
    let T : ℚ := (u : ℚ) - 1
    have hT : 0 < T := by
      dsimp [T]
      have hh : (2 : ℚ) ≤ u := by exact_mod_cast hu
      linarith
    have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    let A := ((affineChildren (u % 105) a b).map fun j =>
      coefficient (u % 105) d (2 ^ j * a) (2 ^ j * b + 1)).foldl max (1 / (256 * (a : ℚ)))
    let X := ((SimplePath.children p).map (weight SimplePath.children SimplePath.cutoff d)).foldl max
      (generic (SimplePath.cutoff p))
    change loss ((1 + 1 / (p : ℚ)) * X) ≤ (1 / (a : ℚ) + A) / T
    have hq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hcut : 2 ≤ SimplePath.cutoff p := by unfold SimplePath.cutoff; omega
    have hg : 1 ≤ generic (SimplePath.cutoff p) := by
      unfold generic
      have hh : (2 : ℚ) ≤ SimplePath.cutoff p := by exact_mod_cast hcut
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hgX : 1 ≤ X := hg.trans (init_le_fold_max _ _)
    have hbase : loss (generic (SimplePath.cutoff p)) ≤ A / T := by
      have hcost : loss (generic (SimplePath.cutoff p)) ≤ (1 / (256 * (a : ℚ))) / T := by
        have hcut' : (1 : ℚ) < SimplePath.cutoff p := by exact_mod_cast (show 1 < SimplePath.cutoff p by omega)
        rw [generic, generic_loss hcut', div_div]
        have hf : ((SimplePath.cutoff p : ℕ) : ℚ) + 1 = 512 * (p : ℚ) := by
          have heq : SimplePath.cutoff p + 1 = 512 * p := by unfold SimplePath.cutoff; omega
          exact_mod_cast heq
        rw [hf]
        have heq : (2 : ℚ) / (512 * (p : ℚ)) = 1 / (256 * p) := by field_simp; ring
        rw [heq]
        apply one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) ha') hT)
        nlinarith only [coordinate_floor he hb]
      exact hcost.trans (div_le_div_of_nonneg_right (init_le_fold_max _ _) hT.le)
    have hX : loss X ≤ A / T := by
      apply loss_fold_max_le _ _ _ hbase
      intro y hy
      obtain ⟨q, hqList, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hm, htrial⟩ := List.mem_filter.mp hqList
      obtain ⟨j, hj, hqeq⟩ := List.mem_map.mp hm
      change SimplePath.passesTrial q = true at htrial
      have hj1 : 1 ≤ j := by simp at hj; omega
      obtain ⟨hre, hrb⟩ := child_coordinates hp he hb hj1
      rw [hqeq] at hre
      have hnew : j ∈ affineChildren (u % 105) a b :=
        List.mem_filter.mpr ⟨hj, trials_admissible hre htrial⟩
      have hq2 : 2 ≤ q := by
        have hh := SimplePath.child_size p hp q hqList
        omega
      have hqa : 0 < 2 ^ j * a := Nat.mul_pos (Nat.two_pow_pos _) ha
      have hpart := ih hq2 hqa hrb hre
      rw [SimplePath.path_eq] at hpart
      have hc : coefficient (u % 105) d (2 ^ j * a) (2 ^ j * b + 1) ≤ A :=
        mem_le_fold_max (List.mem_map.mpr ⟨j, hnew, rfl⟩) _
      exact hpart.trans (div_le_div_of_nonneg_right hc hT.le)
    have hhead : loss (1 + 1 / (p : ℚ)) ≤ (1 / (a : ℚ)) / T := by
      rw [atom_loss hq, div_div]
      exact one_div_le_one_div_of_le (mul_pos ha' hT) (affine_lower he hb)
    calc
      _ ≤ loss (1 + 1 / (p : ℚ)) + loss X := LossBudget.mul_le _ _ (le_add_of_nonneg_right (by positivity)) hgX
      _ ≤ (1 / (a : ℚ)) / T + A / T := add_le_add hhead hX
      _ = _ := by ring


end Erdos1052SizeEight.SimpleResiduePath

namespace Erdos1052SizeEight.SimpleResidueLeaf

open SimpleResiduePath SimpleLeafResidues LossBudget PathEnvelope

private def powers (r : ℕ) : List ℕ :=
  if r % 3 = 1 then [1, 3, 5, 7, 9] else [2, 4, 6, 8, 10]

private def cutoffFactor (r : ℕ) : ℕ := if r % 3 = 1 then 2048 else 4096

private def leafCoefficient (r : ℕ) : ℚ :=
  ((powers r).map fun e =>
    if admissible r (2 ^ e) 1 then coefficient r 3 (2 ^ e) 1 else 0).sum +
  8 / (3 * (cutoffFactor r : ℚ))

private def residueChecked (r : ℕ) : Bool :=
  (r % 3 == 0) || (r % 5 == 0) || (r % 7 == 0) ||
  decide (leafCoefficient r ≤ 12523 / (10000 : ℚ))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 50000 in
private theorem check_all : (List.range 105).all residueChecked = true := by
  decide +kernel

theorem leaf_coefficient_le {u : ℕ} (hu3 : u % 3 ≠ 0) (hu5 : u % 5 ≠ 0) (hu7 : u % 7 ≠ 0) :
    leafCoefficient (u % 105) ≤ 12523 / (10000 : ℚ) := by
  have h := List.all_eq_true.mp check_all (u % 105)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [residueChecked, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 105),
    Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 105), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 105),
    hu3, hu5, hu7] using h

private def headFactor (u e : ℕ) : ℚ :=
  let p := 2 ^ e * u - 1
  if SimplePath.passesTrial p then SimplePath.pathWeight 3 p else 1

private def leafProduct (u : ℕ) : ℚ :=
  ((powers u).map (headFactor u)).prod *
    (3 * ((cutoffFactor u * u : ℕ) : ℚ) / (3 * ((cutoffFactor u * u : ℕ) : ℚ) - 8))

theorem list_prod_one_le (L : List ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ L, 1 ≤ f i) :
    1 ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a (by simp)
    have hl := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    exact (by norm_num : (1 : ℚ) ≤ 1 * 1).trans
      (mul_le_mul ha hl zero_le_one (zero_le_one.trans ha))

theorem list_loss_le (L : List ℕ) (f c : ℕ → ℚ)
    (hf : ∀ e ∈ L, 1 ≤ f e) (hc : ∀ e ∈ L, loss (f e) ≤ c e) :
    loss ((L.map f).prod) ≤ (L.map c).sum := by
  induction L with
  | nil => simp [loss]
  | cons e L ih =>
    have hfs : ∀ x ∈ L, 1 ≤ f x := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (LossBudget.mul_le _ _ (hf e (by simp)) (list_prod_one_le L f hfs)).trans
      (add_le_add (hc e (by simp)) (ih hfs (fun x hx => hc x (List.mem_cons_of_mem _ hx))))

theorem powers_pos {u e : ℕ} (he : e ∈ powers u) : 1 ≤ e := by
  unfold powers at he
  split_ifs at he <;> simp at he <;> omega

theorem head_one_le {u e : ℕ} (hu : 2 ≤ u) (he : 1 ≤ e) :
    1 ≤ headFactor u e := by
  dsimp [headFactor]
  split
  · have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    have hb : 2 ≤ 2 ^ e * u - 1 := by norm_num at h2; omega
    rw [SimplePath.path_eq]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / ((2 ^ e * u - 1 : ℕ) : ℚ))).trans
        (weight_bounds SimplePath.child_size SimplePath.cutoff_size 3 hb).1
  · rfl

theorem coefficient_nonnegative (r d a b : ℕ) : 0 ≤ coefficient r d a b := by
  cases d with
  | zero => exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  | succ d =>
    simp only [coefficient]
    refine add_nonneg (by positivity) ?_
    exact (by positivity : 0 ≤ 1 / (256 * (a : ℚ))).trans (init_le_fold_max _ _)

private def modeled (u e : ℕ) : ℚ :=
  if admissible (u % 105) (2 ^ e) 1 then coefficient (u % 105) 3 (2 ^ e) 1 else 0

theorem head_loss_le {u e : ℕ} (hu : 2 ≤ u) (he : 1 ≤ e) :
    loss (headFactor u e) ≤ modeled u e / ((u : ℚ) - 1) := by
  have hU : (2 : ℚ) ≤ u := by exact_mod_cast hu
  dsimp [headFactor]
  split
  · rename_i hpass
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) he)
    norm_num at h2
    have hb : 2 ≤ 2 ^ e * u - 1 := by omega
    have hadd : 2 ^ e * u - 1 + 1 = 2 ^ e * u := by omega
    have hA := trials_admissible hadd hpass
    rw [modeled, if_pos hA]
    have hpow : 1 < 2 ^ e := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) he
      norm_num at hh
      omega
    exact loss_path_bound 3 hu hb (Nat.two_pow_pos _) hpow hadd
  · rw [loss]
    norm_num
    have hmodel : 0 ≤ modeled u e := by unfold modeled; split <;> first | exact coefficient_nonnegative _ _ _ _ | norm_num
    exact div_nonneg hmodel (by linarith)

theorem sum_map_div (L : List ℕ) (f : ℕ → ℚ) (t : ℚ) :
    (L.map (fun e => f e / t)).sum = (L.map f).sum / t := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih, add_div]

theorem tail_loss (u : ℕ) (hu : 2 ≤ u) :
    loss (3 * ((cutoffFactor u * u : ℕ) : ℚ) / (3 * ((cutoffFactor u * u : ℕ) : ℚ) - 8)) ≤
      (8 / (3 * (cutoffFactor u : ℚ))) / ((u : ℚ) - 1) := by
  have hC : (0 : ℚ) < cutoffFactor u := by unfold cutoffFactor; split <;> norm_num
  have hU : (2 : ℚ) ≤ u := by exact_mod_cast hu
  unfold loss
  push_cast
  rw [inv_div, div_div]
  have hform : 1 - (3 * ((cutoffFactor u : ℚ) * u) - 8) /
      (3 * ((cutoffFactor u : ℚ) * u)) = 8 / (3 * ((cutoffFactor u : ℚ) * u)) := by
    field_simp
    ring
  rw [hform]
  exact div_le_div_of_nonneg_left (by norm_num)
    (mul_pos (mul_pos (by norm_num) hC) (by linarith)) (by nlinarith only [hC])

set_option maxHeartbeats 350000 in
theorem leaf_excess_le {u : ℕ} (hu : 30000 ≤ u)
    (hu3 : u % 3 ≠ 0) (hu5 : u % 5 ≠ 0) (hu7 : u % 7 ≠ 0) :
    leafProduct u - 1 ≤ (12523 / (10000 : ℚ)) / ((u : ℚ) - 1 - 12523 / 10000) := by
  have hU : (30000 : ℚ) ≤ u := by exact_mod_cast hu
  have hsmall : 2 ≤ u := by omega
  let t : ℚ := (u : ℚ) - 1
  have ht : 0 < t := by dsimp [t]; linarith
  have hres : (u % 105) % 3 = u % 3 := Nat.mod_mod_of_dvd _ (by decide)
  have hpowEq : powers (u % 105) = powers u := by rw [powers, powers, hres]
  have hcutEq : cutoffFactor (u % 105) = cutoffFactor u := by rw [cutoffFactor, cutoffFactor, hres]
  have hF : ∀ e ∈ powers u, 1 ≤ headFactor u e := fun e he => head_one_le hsmall (powers_pos he)
  have hprod : 1 ≤ ((powers u).map (headFactor u)).prod := list_prod_one_le _ _ hF
  have htail : 1 ≤ 3 * ((cutoffFactor u * u : ℕ) : ℚ) / (3 * ((cutoffFactor u * u : ℕ) : ℚ) - 8) := by
    push_cast
    have hC : (2048 : ℚ) ≤ cutoffFactor u := by unfold cutoffFactor; split <;> norm_num
    have hval := mul_le_mul hC hU (show (0 : ℚ) ≤ 30000 by norm_num)
      (show (0 : ℚ) ≤ cutoffFactor u by positivity)
    have hPos : 0 < 3 * ((cutoffFactor u : ℚ) * u) - 8 := by linarith
    rw [le_div_iff₀ hPos]
    linarith
  have hleaf : 1 ≤ leafProduct u :=
    (by norm_num : (1 : ℚ) ≤ 1 * 1).trans (mul_le_mul hprod htail zero_le_one (zero_le_one.trans hprod))
  have hhead := list_loss_le (powers u) (headFactor u) (fun e => modeled u e / t)
    hF (fun e he => head_loss_le hsmall (powers_pos he))
  rw [sum_map_div] at hhead
  have hsum : loss (leafProduct u) ≤ leafCoefficient (u % 105) / t := by
    unfold leafProduct
    refine (LossBudget.mul_le _ _ hprod htail).trans ?_
    have hh := add_le_add hhead (tail_loss u hsmall)
    unfold leafCoefficient
    rw [hpowEq, hcutEq, add_div]
    exact hh
  have hbound := hsum.trans (div_le_div_of_nonneg_right (leaf_coefficient_le hu3 hu5 hu7) ht.le)
  have hl := excess_le hleaf (show (12523 / (10000 : ℚ)) / t < 1 by
    rw [div_lt_iff₀ ht]
    dsimp [t]
    linarith) hbound
  refine hl.trans_eq ?_
  dsimp [t]
  have ht' : (u : ℚ) - 1 ≠ 0 := by linarith
  have hden : (u : ℚ) - 1 - 12523 / 10000 ≠ 0 := by linarith
  field_simp


end Erdos1052SizeEight.SimpleResidueLeaf

namespace Erdos1052SizeEight.SimpleEightRounding

open HigherCertificate (precision divUp le_divUp roundedGeneric roundedProduct generic_round
  fold_max_round rounded_product_aux scale)
open SimplePath SimpleResidueLeaf
open PathEnvelope (generic)

private def roundedPath : ℕ → ℕ → ℕ
  | 0, p => roundedGeneric p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (roundedPath depth)
    divUp ((p + 1) * bounds.foldl max (roundedGeneric (512 * p - 1))) p

private def roundedLeaf (u : ℕ) : ℕ :=
  let limit := cutoffFactor u * u
  let head := ((powers u).map fun j => 2 ^ j * u - 1).filter passesTrial
  divUp (3 * limit * roundedProduct (head.map (roundedPath 3))) (3 * limit - 8) - precision

theorem rounded_path (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * pathWeight d p ≤ roundedPath d p := by
  induction d generalizing p with
  | zero => exact generic_round hp
  | succ d ih =>
    let L := (([1,3,5,7].map fun j => 2 ^ j * p - 1).filter passesTrial)
    let A := (L.map (pathWeight d)).foldl max (generic (512*p-1))
    let B := (L.map (roundedPath d)).foldl max (roundedGeneric (512*p-1))
    change (precision : ℚ) * ((1 + 1 / (p : ℚ)) * A) ≤ divUp ((p+1)*B) p
    have hB : (precision : ℚ) * A ≤ B :=
      fold_max_round L _ _ _ _ (generic_round (by omega)) (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
        have hj' : 1 ≤ j := by simp at hj; omega
        have hh := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        exact ih (by omega))
    have hq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hdiv := le_divUp ((p+1)*B) p (by omega)
    push_cast at hdiv
    have he : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / p := by
      field_simp
    rw [he]
    calc
      _ = (((p : ℚ) + 1) / p) * ((precision : ℚ) * A) := by ring
      _ ≤ (((p : ℚ) + 1) / p) * (B : ℚ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact hdiv

private theorem product_head {u : ℕ} (l : List ℕ) :
    ((((l.map fun j => 2 ^ j * u - 1).filter passesTrial).map (pathWeight 3)).prod) =
    (l.map (headFactor u)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : passesTrial (2 ^ j * u - 1) = true <;> simp [headFactor, h, ih]

theorem rounded_leaf {u : ℕ} (hu : 2 ≤ u) :
    (precision : ℚ) * (leafProduct u - 1) ≤ roundedLeaf u := by
  let J := powers u
  let cutoff := cutoffFactor u * u
  let L := (J.map fun j => 2 ^ j * u - 1).filter passesTrial
  let A := (L.map (pathWeight 3)).prod
  let B := roundedProduct (L.map (roundedPath 3))
  unfold leafProduct
  rw [← product_head (powers u)]
  change (precision : ℚ) * (A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) - 1) ≤
    (divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ)
  have hc : 8 < 3 * cutoff := by dsimp [cutoff, cutoffFactor]; split <;> omega
  have hcq : (8 : ℚ) < 3 * cutoff := by exact_mod_cast hc
  have hB : (precision : ℚ) * A ≤ B := by
    have h := rounded_product_aux L (pathWeight 3) (roundedPath 3) 1 precision
      zero_le_one (by simp) (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
        have hj' : 1 ≤ j := powers_pos hj
        have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        have hp : 2 ≤ 2 ^ j * u - 1 := by omega
        have hn := (PathEnvelope.weight_bounds child_size cutoff_size 3 hp).1
        rw [← path_eq] at hn
        exact ⟨(by positivity : (0 : ℚ) ≤ 1 + 1 / ((2 ^ j * u - 1 : ℕ) : ℚ)).trans hn,
          rounded_path 3 hp⟩)
    simpa [A, B, roundedProduct] using h
  have hdiv := le_divUp (3 * cutoff * B) (3 * cutoff - 8) (by omega)
  push_cast [Nat.cast_sub (by omega : 8 ≤ 3 * cutoff)] at hdiv
  have hM : (precision : ℚ) * A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) ≤
      divUp (3 * cutoff * B) (3 * cutoff - 8) := by
    apply le_trans (mul_le_mul_of_nonneg_right hB (div_nonneg (by positivity) (by linarith)))
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hsub := Nat.sub_le_iff_le_add.mp (le_rfl (a := divUp (3 * cutoff * B) (3 * cutoff - 8) - precision))
  have hsub' : (divUp (3 * cutoff * B) (3 * cutoff - 8) : ℚ) ≤
      ((divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ) : ℚ) + precision := by
    exact_mod_cast hsub
  linarith

private def roundedCovered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if p < 48000 ∧ passesTrial p = true then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (scale * roundedLeaf p ≤ precision * w)
  else true

private def roundedChunk (pairs : List (ℕ × ℕ)) (k first block : ℕ) : Bool :=
  (List.range 32).all fun i => roundedCovered pairs k (first + 2 * (32 * block + i))

theorem of_rounded_chunk {pairs : List (ℕ × ℕ)} {k first blocks p : ℕ}
    (hchunks : ∀ j < blocks, roundedChunk pairs k first j = true)
    (hp2 : 2 ≤ p) (hfirst : first ≤ p) (hlast : p < first + 64 * blocks)
    (hodd : p % 2 = 1) (hbase : first % 2 = 1) (hhi : p < 48000)
    (htrial : passesTrial p = true) :
    ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      (leafProduct p - 1) ≤ (pair.2 : ℚ) / scale := by
  let i := (p - first) / 2
  let j := i / 32
  let s := i % 32
  have hp : p = first + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < blocks := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp (hchunks j hj) s (List.mem_range.mpr hs)
  change roundedCovered pairs k (first + 2 * (32 * j + s)) = true at hh
  rw [← hp] at hh
  have hh' : ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      scale * roundedLeaf p ≤ precision * pair.2 := by
    simpa [roundedCovered, hhi, htrial, List.any_eq_true] using hh
  obtain ⟨pair, hm, hc, hw⟩ := hh'
  refine ⟨pair, hm, hc, ?_⟩
  have hw' : (scale : ℚ) * roundedLeaf p ≤ (precision : ℚ) * pair.2 := by exact_mod_cast hw
  have hr := mul_le_mul_of_nonneg_left (rounded_leaf hp2) (show 0 ≤ (scale : ℚ) by positivity)
  apply (le_div_iff₀ (by decide : 0 < (scale : ℚ))).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (precision : ℚ) by decide)
  calc
    _ = (scale : ℚ) * ((precision : ℚ) * (leafProduct p - 1)) := by ring
    _ ≤ _ := hr.trans hw'


end Erdos1052SizeEight.SimpleEightRounding

namespace Erdos1052SizeEight.EightFastTrial

open HigherCertificate (precision divUp roundedGeneric roundedProduct scale)
open SimplePath SimpleResidueLeaf SimpleEightRounding

private def modulus : ℕ := 1557158963133076272924334897669614824908050839036260883741259035066268851592642398036145

private def trial (p : ℕ) : Bool := Nat.gcd modulus p == 1

theorem trial_eq (p : ℕ) : trial p = passesTrial p := by
  have hprod : trialDivisors.prod = modulus := by decide
  have hprimes : trialDivisors.all (fun p => decide p.Prime) = true := by decide +kernel
  apply Bool.eq_iff_iff.mpr
  rw [trial, beq_iff_eq, passesTrial, List.all_eq_true, ← hprod]
  change Nat.Coprime trialDivisors.prod p ↔ _
  rw [Nat.coprime_list_prod_left_iff]
  constructor <;> intro h d hd
  · have hp := of_decide_eq_true (List.all_eq_true.mp hprimes d hd)
    simpa [Nat.dvd_iff_mod_eq_zero] using hp.coprime_iff_not_dvd.mp (h d hd)
  · have hp := of_decide_eq_true (List.all_eq_true.mp hprimes d hd)
    apply hp.coprime_iff_not_dvd.mpr
    simpa [Nat.dvd_iff_mod_eq_zero] using h d hd

private def fastPath : ℕ → ℕ → ℕ
  | 0, p => roundedGeneric p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter trial).map (fastPath depth)
    divUp ((p + 1) * bounds.foldl max (roundedGeneric (512 * p - 1))) p

theorem fast_path_eq (d p : ℕ) : fastPath d p = roundedPath d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have htrial : trial = passesTrial := funext trial_eq
    have hpath : fastPath d = roundedPath d := funext ih
    simp only [fastPath, roundedPath, htrial, hpath]

private def fastLeaf (u : ℕ) : ℕ :=
  let limit := cutoffFactor u * u
  let head := ((powers u).map fun j => 2 ^ j * u - 1).filter trial
  divUp (3 * limit * roundedProduct (head.map (fastPath 3))) (3 * limit - 8) - precision

theorem fast_leaf_eq (u : ℕ) : fastLeaf u = roundedLeaf u := by
  have htrial : trial = passesTrial := funext trial_eq
  have hpath : fastPath 3 = roundedPath 3 := funext (fast_path_eq 3)
  simp only [fastLeaf, roundedLeaf, htrial, hpath]

private def fastCovered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if p < 48000 ∧ trial p = true then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (scale * fastLeaf p ≤ precision * w)
  else true

private def fastChunk (pairs : List (ℕ × ℕ)) (k first block : ℕ) : Bool :=
  (List.range 32).all fun i => fastCovered pairs k (first + 2 * (32 * block + i))

theorem fast_chunk_eq (pairs : List (ℕ × ℕ)) (k first block : ℕ) :
    fastChunk pairs k first block = roundedChunk pairs k first block := by
  simp only [fastChunk, roundedChunk, fastCovered, roundedCovered, trial_eq, fast_leaf_eq]


end Erdos1052SizeEight.EightFastTrial

namespace Erdos1052SizeEight.SimpleEightFrontier

private def frontier : List (ℕ × ℕ) :=
  [
   (20843, 14), (20845, 401), (20858, 5294), (20863, 13409), (20894, 19534),
   (21173, 19629), (21551, 20071), (21556, 21902), (22542, 22568), (22664, 22878),
   (22904, 23177), (24788, 23636), (25151, 24087), (26673, 24267), (27518, 26623),
   (28255, 26921), (28327, 32016), (32498, 34658), (32593, 36979), (34951, 39371),
   (41015, 42477), (42103, 42904), (43476, 44287), (44403, 46910), (47571, 47642),
   (55215, 58057), (56088, 58250), (58861, 59592), (60092, 60257), (61877, 65315),
   (63287, 66194), (65015, 76107), (80573, 78713), (91751, 92163), (96983, 107023),
   (135116, 140514), (146391, 175557)]

end Erdos1052SizeEight.SimpleEightFrontier

open scoped BigOperators

namespace Erdos1052SizeEight.SimpleEightOptimization

open SimpleEightFrontier

private abbrev slope : ℚ := 12524 / 10000

private theorem frontier_check (pair : ℕ × ℕ) (hm : pair ∈ frontier) :
    (pair.2 : ℚ) ≤ 6 / 5 * pair.1 ∧
    ((pair.2 : ℚ) + slope * (155706 - pair.1) ≤ 188490 ∨
      (pair.2 : ℚ) + 6 / 5 * (155706 - pair.1) + 3276 ≤ 188490) ∧
    ((pair.2 : ℚ) + slope * (155706 - pair.1) ≤ 188490 ∨
      (pair.2 : ℚ) + 4 * 26093 ≤ 188490) := by
  simp only [frontier, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num [slope]

theorem optimize (C W : ℕ → ℚ) (A : Finset ℕ) (hcard : A.card = 5)
    (hcost : ∑ a ∈ A, C a ≤ 155706)
    (hpoint : ∀ a ∈ A,
      (W a ≤ 26093 ∧ W a ≤ slope * C a) ∨
      ∃ pair ∈ frontier, (pair.1 : ℚ) ≤ C a ∧ W a ≤ pair.2) :
    ∑ a ∈ A, W a ≤ 188490 := by
  classical
  let Near (a : ℕ) := ∃ pair ∈ frontier, (pair.1 : ℚ) ≤ C a ∧ W a ≤ pair.2
  have hlow (a : ℕ) (ha : a ∈ A) (hn : ¬ Near a) :
      W a ≤ 26093 ∧ W a ≤ slope * C a := (hpoint a ha).resolve_right hn
  have hptNear (a : ℕ) (hn : Near a) : W a ≤ 6 / 5 * C a := by
    obtain ⟨pair, hm, hc, hw⟩ := hn
    have hc' := (frontier_check pair hm).1
    linarith
  have hptSlope (a : ℕ) (ha : a ∈ A) : W a ≤ slope * C a := by
    obtain hh | ⟨pair, hm, hc, hw⟩ := hpoint a ha
    · exact hh.2
    have hn := (frontier_check pair hm).1
    have hnonneg : (0 : ℚ) ≤ pair.1 := by positivity
    unfold slope
    linarith
  have hptPenalty (a : ℕ) (ha : a ∈ A) : W a ≤ 6 / 5 * C a + 1092 := by
    obtain ⟨h1, h2⟩ | hn := hpoint a ha
    · unfold slope at h2
      linarith
    · linarith [hptNear a hn]
  by_cases hex : ∃ a ∈ A, Near a
  swap
  · have hb := Finset.sum_le_sum (fun a ha => (hlow a ha (fun hn => hex ⟨a, ha, hn⟩)).1)
    change (∑ a ∈ A, W a) ≤ ∑ _a ∈ A, (26093 : ℚ) at hb
    rw [Finset.sum_const, hcard] at hb
    norm_num at hb
    linarith
  obtain ⟨a, ha, pair, hm, hc, hw⟩ := hex
  let R := A.erase a
  have hrCard : R.card = 4 := by rw [Finset.card_erase_of_mem ha, hcard]
  have hrSub : R ⊆ A := Finset.erase_subset a A
  have hsumC : (∑ x ∈ R, C x) + C a = ∑ x ∈ A, C x := Finset.sum_erase_add A C ha
  have hsumW : (∑ x ∈ R, W x) + W a = ∑ x ∈ A, W x := Finset.sum_erase_add A W ha
  have hrCost : ∑ x ∈ R, C x ≤ 155706 - pair.1 := by linarith
  have hrSlope : ∑ x ∈ R, W x ≤ slope * (155706 - pair.1) := by
    have hh := Finset.sum_le_sum (fun x (hx : x ∈ R) => hptSlope x (hrSub hx))
    change (∑ x ∈ R, W x) ≤ ∑ x ∈ R, slope * C x at hh
    rw [← Finset.mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hrCost (by norm_num [slope]))
  by_cases hexR : ∃ b ∈ R, Near b
  · obtain ⟨b, hb, hbn⟩ := hexR
    let T := R.erase b
    have htCard : T.card = 3 := by rw [Finset.card_erase_of_mem hb, hrCard]
    have htSub : T ⊆ R := Finset.erase_subset b R
    have ht := Finset.sum_le_sum (fun x (hx : x ∈ T) => hptPenalty x (hrSub (htSub hx)))
    change (∑ x ∈ T, W x) ≤ ∑ x ∈ T, (6 / 5 * C x + 1092) at ht
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, htCard] at ht
    norm_num at ht
    have htC : (∑ x ∈ T, C x) + C b = ∑ x ∈ R, C x := Finset.sum_erase_add R C hb
    have htW : (∑ x ∈ T, W x) + W b = ∑ x ∈ R, W x := Finset.sum_erase_add R W hb
    have hrPenalty : ∑ x ∈ R, W x ≤ 6 / 5 * (155706 - pair.1) + 3276 := by
      linarith [hptNear b hbn]
    obtain h | h := (frontier_check pair hm).2.1 <;> linarith
  · have hrFew := Finset.sum_le_sum (fun x (hx : x ∈ R) =>
      (hlow x (hrSub hx) (fun hn => hexR ⟨x, hx, hn⟩)).1)
    change (∑ x ∈ R, W x) ≤ ∑ _x ∈ R, (26093 : ℚ) at hrFew
    rw [Finset.sum_const, hrCard] at hrFew
    norm_num at hrFew
    obtain h | h := (frontier_check pair hm).2.2 <;> linarith


end Erdos1052SizeEight.SimpleEightOptimization

open scoped BigOperators

namespace Erdos1052SizeEight.HigherCertificate

private def fixed : Finset ℕ := {65537, 414721, 44479210368001}
private def reciprocal (k p : ℕ) : ℚ := 1 / ((p : ℚ) - k - 2)
private def atom (k p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - k - 2)

theorem atom_eq (k p : ℕ) (hp : k + 3 ≤ p) :
    atom k p = 1 + ((k : ℚ) + 3) * reciprocal k p := by
  have hh : (k : ℚ) + 3 ≤ p := by exact_mod_cast hp
  have hd : (p : ℚ) - k - 2 ≠ 0 := by linarith
  unfold atom reciprocal
  field_simp
  ring

theorem sum_le_product (A : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ p ∈ A, 0 ≤ x p) :
    1 + ∑ p ∈ A, x p ≤ ∏ p ∈ A, (1 + x p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hxp := hx p (Finset.mem_insert_self p A)
    have hxA : ∀ y ∈ A, 0 ≤ x y := fun y hy => hx y (Finset.mem_insert_of_mem hy)
    have hs : 0 ≤ ∑ y ∈ A, x y := Finset.sum_nonneg hxA
    calc
      _ ≤ (1 + x p) * (1 + ∑ y ∈ A, x y) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hxA) (by linarith)

theorem admit_sum (k : ℕ) (A : Finset ℕ) (hk : ∀ p ∈ A, k + 3 ≤ p) :
    1 + ((k : ℚ) + 3) * (∑ p ∈ A, reciprocal k p) ≤ ∏ p ∈ A, atom k p := by
  rw [Finset.mul_sum]
  exact (sum_le_product A (fun p => ((k : ℚ) + 3) * reciprocal k p) (fun p hp => by
    have hh : (k : ℚ) + 3 ≤ p := by exact_mod_cast hk p hp
    exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith)))).trans_eq
      (Finset.prod_congr rfl fun p hp => (atom_eq k p (hk p hp)).symm)

theorem cost_caps {k : ℕ} (hk : k = 5 ∨ k = 6) (S : Finset ℕ) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, k + 3 ≤ p) (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097) :
    (∀ p ∈ S, (if k = 5 then 4538 else 5157) ≤ p) ∧
    (∑ p ∈ S \ fixed, reciprocal k p) <
      (if k = 5 then 220733 else 194241) / (1000000000 : ℚ) ∧
    (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / (4000 : ℚ) := by
  classical
  have hprod := Finset.prod_sdiff hfixed (f := atom k)
  have hR := admit_sum k (S \ fixed) (fun p hp => hmin p (Finset.mem_sdiff.mp hp).1)
  have hcost : ∑ p ∈ S \ fixed, reciprocal k p <
      (if k = 5 then 220733 else 194241) / (1000000000 : ℚ) := by
    rw [← hprod] at hadm
    rcases hk with rfl | rfl
    · have hf : ∏ p ∈ fixed, atom 5 p =
          (65538 / 65530) * (414722 / 414714) * (44479210368002 / 44479210367994 : ℚ) := by
        unfold fixed
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        norm_num [atom]
      rw [hf] at hadm
      norm_num at hadm hR ⊢
      linarith
    · have hf : ∏ p ∈ fixed, atom 6 p =
          (65538 / 65529) * (414722 / 414713) * (44479210368002 / 44479210367993 : ℚ) := by
        unfold fixed
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        norm_num [atom]
      rw [hf] at hadm
      norm_num at hadm hR ⊢
      linarith
  have hpos (p : ℕ) (hp : p ∈ S) : 0 ≤ reciprocal k p := by
    have hh : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
    exact div_nonneg (by norm_num) (by linarith)
  refine ⟨?_, hcost, ?_⟩
  · intro p hp
    by_cases h : p ∈ fixed
    · have he : p = 65537 ∨ p = 414721 ∨ p = 44479210368001 := by
        simpa [fixed] using h
      rcases hk with rfl | rfl <;> simp <;> omega
    · have hps : p ∈ S \ fixed := Finset.mem_sdiff.mpr ⟨hp, h⟩
      have hsingle := Finset.single_le_sum (f := reciprocal k)
        (fun q hq => hpos q (Finset.mem_sdiff.mp hq).1) hps
      have hsmall := hsingle.trans_lt hcost
      have hpq : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
      unfold reciprocal at hsmall
      have hden : 0 < (p : ℚ) - k - 2 := by linarith
      have hlo := (div_lt_iff₀ hden).mp hsmall
      rcases hk with rfl | rfl
      · norm_num at hlo ⊢
        by_contra hp
        have hh : (p : ℚ) ≤ 4537 := by exact_mod_cast (show p ≤ 4537 by omega)
        linarith
      · norm_num at hlo ⊢
        by_contra hp
        have hh : (p : ℚ) ≤ 5156 := by exact_mod_cast (show p ≤ 5156 by omega)
        linarith
  · have h := (admit_sum k S hmin).trans hadm
    have hh := Finset.sum_le_sum (s := S) (fun (p : ℕ) hp => show 1 / ((p : ℚ) - 1) ≤ reciprocal k p from by
      have hpq : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
      exact one_div_le_one_div_of_le (by linarith) (by linarith))
    refine hh.trans ?_
    rcases hk with rfl | rfl <;> norm_num at h ⊢ <;> linarith


end Erdos1052SizeEight.HigherCertificate

namespace Erdos1052SizeEight.HigherCertificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem composites_small (S : Finset ℕ) (hmin : ∀ p ∈ S, 4538 ≤ p)
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000) :
    (4 * 4538 / (3 * 4538 - 4) : ℚ) *
      ((∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) - 1 -
        ∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 5000000 := by
  let x (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)
  let X := ∑ p ∈ S, x p
  let P := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)
  let Y := ∑ p ∈ S, 1 / (p : ℚ)
  change _ * (P - 1 - Y) ≤ _
  change X ≤ _ at hsum
  have hpos (p : ℕ) (hp : p ∈ S) : (4538 : ℚ) ≤ p := by exact_mod_cast (hmin p hp)
  have hn (p : ℕ) (hp : p ∈ S) : 0 ≤ x p := div_nonneg (by norm_num) (by linarith [hpos p hp])
  have hX : 0 ≤ X := Finset.sum_nonneg hn
  have hfac : (∏ p ∈ S, (1 + x p)) = P := Finset.prod_congr rfl fun p hp => by
    dsimp [x]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    field_simp
    ring
  have hP := one_sub_sum_mul_prod_le S x hn
  change (1-X) * _ ≤ 1 at hP
  rw [hfac] at hP
  have hXX : X * X ≤ (1 / 4000 : ℚ) * (1 / 4000) :=
    mul_le_mul hsum hsum hX (by norm_num)
  have he : (1-X) * (P - 1 - X) ≤ (1-X) * (1 / (4000 * 3999) : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 1 / (4000 * 3999) by norm_num)]
  have hPX := le_of_mul_le_mul_left he (show 0 < 1-X by linarith)
  have hsub : X - Y ≤ X / 4538 := by
    dsimp [X, Y]
    rw [← Finset.sum_sub_distrib, div_eq_mul_one_div (∑ p ∈ S, x p), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hq : (p : ℚ) ≠ 0 := by linarith [hpos p hp]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    have ee : x p - 1 / (p : ℚ) = x p * (1 / (p : ℚ)) := by
      dsimp [x]
      field_simp
      ring
    rw [ee]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (hpos p hp)) (hn p hp)
  have hsub' : X - Y ≤ (1 / 4000 : ℚ) / 4538 :=
    hsub.trans (div_le_div_of_nonneg_right hsum (by norm_num))
  linarith


end Erdos1052SizeEight.HigherCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.HigherCertificate

theorem fold_bound {values : List (ℕ × ℕ)} {cap b : ℕ} (gain : ℕ → ℕ → ℕ) :
    b ≤ values.foldl (fun best (c,w) =>
      if c ≤ cap then max best (gain c w) else best) b := by
  induction values generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h : b ≤ if x.1 ≤ cap then max b (gain x.1 x.2) else b := by
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    exact h.trans ih

theorem fold_bound_of_mem {values : List (ℕ × ℕ)} {cap b c w : ℕ}
    (gain : ℕ → ℕ → ℕ) (hm : (c,w) ∈ values) (hc : c ≤ cap) :
    gain c w ≤ values.foldl (fun best (c,w) =>
      if c ≤ cap then max best (gain c w) else best) b := by
  induction values generalizing b with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | hx
    · simp only [List.foldl_cons, if_pos hc]
      exact (le_max_right _ _).trans (fold_bound gain)
    · simp only [List.foldl_cons]
      exact ih hx

theorem tail_first (n : ℕ) :
    (n : ℚ) * (4 * scale) / 89996 ≤ ((n * (4 * scale) + 89995) / 89996 : ℕ) := by
  have h (z : ℕ) : z ≤ 89996 * ((z + 89995) / 89996) := by omega
  have h' := h (n * (4 * scale))
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 89996)).2
  have hh : ((n * (4 * scale) : ℕ) : ℚ) ≤
      ((89996 * ((n * (4 * scale) + 89995) / 89996) : ℕ) : ℚ) := by exact_mod_cast h'
  push_cast at hh
  linarith

theorem tail_second (rem n : ℕ) :
    120000 * ((rem : ℚ) + n) / 89996 ≤
      ((120000 * (rem + n) + 89995) / 89996 : ℕ) := by
  have h : 120000 * (rem + n) ≤ 89996 * ((120000 * (rem + n) + 89995) / 89996) := by omega
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 89996)).2
  have hh : ((120000 * (rem+n) : ℕ) : ℚ) ≤
      ((89996 * ((120000 * (rem+n) + 89995) / 89996) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hh
  linarith

theorem optimize (pairs : List (ℕ × ℕ)) (C W : ℕ → ℚ) (A : Finset ℕ)
    (hCn : ∀ a, 0 ≤ C a) (n rem : ℕ) (hcard : A.card = n)
    (hcost : ∑ a ∈ A, C a < (rem : ℚ) + 1)
    (hpoint : ∀ a ∈ A,
      (W a ≤ 4 * scale / 89996 ∧ W a ≤ 120000 / 89996 * C a) ∨
      ∃ pair ∈ pairs, (pair.1 : ℚ) ≤ C a ∧ W a ≤ pair.2) :
    ∑ a ∈ A, W a ≤ maxScore pairs n rem := by
  classical
  induction n generalizing A rem with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp [maxScore]
  | succ n ih =>
    by_cases htail : ∀ a ∈ A, W a ≤ 4 * scale / 89996 ∧ W a ≤ 120000 / 89996 * C a
    · have hfirst := Finset.sum_le_sum (fun a ha => (htail a ha).1)
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hfirst
      have hsecond := Finset.sum_le_sum (fun a ha => (htail a ha).2)
      rw [← Finset.mul_sum] at hsecond
      have hr : (rem : ℚ) + 1 ≤ (rem : ℚ) + (n + 1 : ℕ) := by push_cast; linarith
      have hr' := (mul_le_mul_of_nonneg_left (hcost.le.trans hr)
        (by norm_num : (0 : ℚ) ≤ 120000 / 89996))
      change _ ≤ (↑(maxScore pairs (n + 1) rem) : ℚ)
      have ht : tail rem (n+1) ≤ maxScore pairs (n+1) rem :=
        fold_bound (fun c w => w + maxScore pairs n (rem - c))
      refine le_trans ?_ (show (tail rem (n+1) : ℚ) ≤ _ by exact_mod_cast ht)
      rw [tail, Nat.cast_min]
      apply le_min
      · have hh : (∑ a ∈ A, W a) ≤ ((n+1 : ℕ) : ℚ) * (4 * scale) / 89996 := by
          simpa only [div_eq_mul_inv, mul_assoc] using hfirst
        exact hh.trans (tail_first (n+1))
      · have hh : 120000 / 89996 * ((rem : ℚ) + (n+1 : ℕ)) ≤
            ((120000 * (rem + (n+1)) + 89995) / 89996 : ℕ) := by
          simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using tail_second rem (n+1)
        exact hsecond.trans (hr'.trans hh)
    · obtain ⟨a, hbad⟩ := not_forall.mp htail
      obtain ⟨ha, hnot⟩ := Classical.not_imp.mp hbad
      obtain ⟨⟨c,w⟩, hm, hc, hw⟩ := (hpoint a ha).resolve_left hnot
      have hErase := Finset.sum_erase_add A C ha
      have hnonneg : 0 ≤ ∑ x ∈ A.erase a, C x := Finset.sum_nonneg (fun x _ => hCn x)
      have hcr : c ≤ rem := by
        have hlt : (c : ℚ) < (rem : ℚ) + 1 := by linarith
        have hh : c < rem + 1 := by exact_mod_cast hlt
        omega
      have hRem : ∑ x ∈ A.erase a, C x < ((rem - c : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub hcr]
        linarith
      have hCard : (A.erase a).card = n := by
        rw [Finset.card_erase_of_mem ha, hcard]
        omega
      have hsmall := ih (A.erase a) (rem-c) hCard hRem
        (fun x hx => hpoint x (Finset.mem_of_mem_erase hx))
      have hW := Finset.sum_erase_add A W ha
      have hgain : ∑ x ∈ A, W x ≤ (w : ℚ) + maxScore pairs n (rem - c) := by
        linarith
      refine hgain.trans ?_
      exact_mod_cast (fold_bound_of_mem (b := tail rem (n+1))
        (fun c w => w + maxScore pairs n (rem-c)) hm hcr)


end Erdos1052SizeEight.HigherCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.HigherCertificate

open FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def sharpen (S : Finset ℕ) (u : ℕ) : Prop :=
  u ∈ S ∧ (u < 30000 ∨ u = 65537 ∨ u = 414721)

private instance (S : Finset ℕ) (u : ℕ) : Decidable (sharpen S u) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

private def weight (S : Finset ℕ) (u : ℕ) : ℚ :=
  if sharpen S u then leafIncrement u
  else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

theorem weight_nonneg (S : Finset ℕ) {u : ℕ} (hu : 4538 ≤ u) (h3 : u % 3 ≠ 0) :
    0 ≤ weight S u := by
  rw [weight]
  split
  · have hh := bounded_fiber (show 3931 ≤ u by omega) h3 ∅ (by simp)
    simp only [Finset.prod_empty] at hh
    linarith
  · have hh : (4538 : ℚ) ≤ u := by exact_mod_cast hu
    split_ifs <;> apply div_nonneg <;> linarith

theorem pointwise_large (k : ℕ) (S : Finset ℕ) {u : ℕ} (hu : 30000 ≤ u)
    (hk : k + 3 ≤ u) (h : ¬ sharpen S u) :
    (scale : ℚ) * weight S u ≤ 4 * scale / 89996 ∧
    (scale : ℚ) * weight S u ≤ 120000 / 89996 * ((scale : ℚ) * reciprocal k u) := by
  have hu' : (30000 : ℚ) ≤ u := by exact_mod_cast hu
  have hk' : (k : ℚ) + 3 ≤ u := by exact_mod_cast hk
  have hle := xw_le (by decide : 2 ≤ 30000) hu
  have hcoef : 4 / 3 * (3 * ((30000 : ℕ) : ℚ) / (3 * ((30000 : ℕ) : ℚ) - 4)) =
      (120000 / 89996 : ℚ) := by norm_num
  rw [hcoef] at hle
  have hkn : (0 : ℚ) ≤ k := by positivity
  have hrecip : 1 / (u : ℚ) ≤ reciprocal k u :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [weight, if_neg h]
  have hle' := mul_le_mul_of_nonneg_left hle (show (0 : ℚ) ≤ scale by positivity)
  rw [← mul_assoc] at hle'
  refine ⟨hle'.trans ?_, hle'.trans ?_⟩
  · have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 30000) hu'
    refine (mul_le_mul_of_nonneg_left h1
      (show (0 : ℚ) ≤ (scale : ℚ) * (120000 / 89996) by positivity)).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left hrecip
      (show (0 : ℚ) ≤ (scale : ℚ) * (120000 / 89996) by positivity)).trans_eq ?_
    ring

theorem pointwise_table (k : ℕ) (S : Finset ℕ) (pairs : List (ℕ × ℕ)) {u : ℕ}
    (hu : u ∈ S) (hsmall : u < 30000) (hk : k + 3 ≤ u)
    (hcover : ∃ pair ∈ pairs, pair.1 * (u - k - 2) ≤ scale ∧
      leafIncrement u ≤ (pair.2 : ℚ) / scale) :
    ∃ pair ∈ pairs, (pair.1 : ℚ) ≤ (scale : ℚ) * reciprocal k u ∧
      (scale : ℚ) * weight S u ≤ pair.2 := by
  obtain ⟨pair, hm, hc, hw⟩ := hcover
  have hk' : (k : ℚ) + 3 ≤ u := by exact_mod_cast hk
  have hd : 0 < (u : ℚ) - k - 2 := by linarith
  have hh : (pair.1 : ℚ) * ((u : ℚ) - k - 2) ≤ scale := by
    have hh : (pair.1 : ℚ) * ((u - k - 2 : ℕ) : ℚ) ≤ scale := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hh
    simpa using hh
  refine ⟨pair, hm, ?_, ?_⟩
  · rw [reciprocal, mul_one_div]
    exact (le_div_iff₀ hd).mpr hh
  · rw [weight, if_pos (show sharpen S u from ⟨hu, Or.inl hsmall⟩)]
    have hh := (le_div_iff₀ (show (0 : ℚ) < scale by decide)).mp hw
    linarith

theorem fixed_cost (S : Finset ℕ) (hfixed : fixed ⊆ S) :
    ∑ p ∈ fixed, weight S p + 1 / 5000000 ≤ (4106 : ℚ) / scale := by
  have hf : 65537 ∈ S := hfixed (by decide)
  have hm : 414721 ∈ S := hfixed (by decide)
  unfold fixed
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h₁ : weight S 65537 = leafIncrement 65537 := by simp [weight, sharpen, hf]
  have h₂ : weight S 414721 = leafIncrement 414721 := by simp [weight, sharpen, hm]
  have h₃ : weight S 44479210368001 = 4 / (3 * (44479210368001 : ℚ) - 4) := by
    simp [weight, sharpen]
  rw [h₁, h₂, h₃]
  decide +kernel

theorem budget (k rem extra bound low : ℕ) (pairs : List (ℕ × ℕ)) (S U : Finset ℕ)
    (hfixed : fixed ⊆ S) (hcard : S.card = k) (hmin : ∀ p ∈ S, k + 3 ≤ p)
    (hlo : ∀ p ∈ S, low ≤ p) (h4538 : 4538 ≤ low)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcost : (∑ p ∈ S \ fixed, reciprocal k p) < ((rem : ℚ) + 1) / scale)
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000)
    (hcover : ∀ u, low ≤ u → u < 30000 → u.Prime →
      ∃ pair ∈ pairs, pair.1 * (u - k - 2) ≤ scale ∧
        leafIncrement u ≤ (pair.2 : ℚ) / scale)
    (hcount : k - 3 = extra) (hmax : maxScore pairs extra rem + 4106 ≤ bound)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, weight S u ≤ (bound : ℚ) / scale := by
  classical
  have hL (p : ℕ) (hp : p ∈ S) : 4538 ≤ p := h4538.trans (hlo p hp)
  have hUlower (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hL _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h3 (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime p hp)).mp
      (Nat.dvd_of_mod_eq_zero h)
    have h' := hL p hp
    omega
  have hweights := weight_sum_le S U (weight S) (4 * 4538 / (3 * 4538 - 4))
    (by norm_num) hprime hU (fun p hp => weight_nonneg S (hL p hp) (h3 p hp))
    (fun u hu hnot => by
      have ht := xw_le (show 2 ≤ 4538 by decide) (hUlower u hu)
      have hcoef : 4 / 3 * (3 * ((4538 : ℕ) : ℚ) / (3 * ((4538 : ℕ) : ℚ) - 4)) =
          (4 * 4538 / (3 * 4538 - 4) : ℚ) := by norm_num
      rw [hcoef] at ht
      simpa [weight, sharpen, hnot] using ht)
  have hcomp := composites_small S hL hsum
  have hsplit := Finset.sum_sdiff hfixed (f := weight S)
  have hf := fixed_cost S hfixed
  have hcd : (S \ fixed).card = extra := by
    rw [Finset.card_sdiff_of_subset hfixed, hcard, show fixed.card = 3 by decide, hcount]
  let C (u : ℕ) : ℚ := if u ∈ S then (scale : ℚ) * reciprocal k u else 0
  let W (u : ℕ) : ℚ := (scale : ℚ) * weight S u
  have hc (u : ℕ) : 0 ≤ C u := by
    dsimp [C]
    split
    · rename_i hm
      have hh : (k : ℚ) + 3 ≤ u := by exact_mod_cast hmin u hm
      exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith))
    · exact le_rfl
  have hC (u : ℕ) (hu : u ∈ S \ fixed) : C u = (scale : ℚ) * reciprocal k u :=
    if_pos (Finset.mem_sdiff.mp hu).1
  have hcost' : ∑ u ∈ S \ fixed, C u < (rem : ℚ) + 1 := by
    rw [Finset.sum_congr rfl hC, ← Finset.mul_sum]
    have hh := (lt_div_iff₀ (show (0 : ℚ) < scale by decide)).mp hcost
    linarith
  have hs := optimize pairs C W (S \ fixed) hc extra rem hcd hcost' (fun u hu => by
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hu
    rw [hC u hu]
    by_cases hsmall : u < 30000
    · exact Or.inr (pointwise_table k S pairs hm hsmall (hmin u hm)
        (hcover u (hlo u hm) hsmall (hprime u hm)))
    · exact Or.inl (pointwise_large k S (by omega) (hmin u hm) (by
        rintro ⟨_, he | he | he⟩
        · exact hsmall he
        · exact hn (by simp [fixed, he])
        · exact hn (by simp [fixed, he]))))
  change ∑ u ∈ S \ fixed, (scale : ℚ) * weight S u ≤ _ at hs
  rw [← Finset.mul_sum] at hs
  have hrem : (∑ u ∈ S \ fixed, weight S u) ≤ (maxScore pairs extra rem : ℚ) / scale := by
    apply (le_div_iff₀ (show (0 : ℚ) < scale by decide)).mpr
    simpa [mul_comm] using hs
  have hmax' : (maxScore pairs extra rem : ℚ) + 4106 ≤ bound := by exact_mod_cast hmax
  norm_num [scale] at hweights hcomp hf hrem ⊢
  linarith


end Erdos1052SizeEight.HigherCertificate

open scoped BigOperators

namespace Erdos1052SizeEight.SimpleResidueFiber

open Erdos1052SizeEight.WeightedFiber
open Erdos1052SizeEight.PathEnvelope
open Erdos1052SizeEight.SimplePath Erdos1052SizeEight.SimpleResidueLeaf

private def leafCutoff (u : ℕ) : ℕ := cutoffFactor u * u

private theorem small_exponent {u k p : ℕ} (_hu : 3931 ≤ u) (_hu3 : u % 3 ≠ 0)
    (hk : 1 ≤ k) (he : p + 1 = 2 ^ k * u) (hm : (p + 1) % 3 = 2)
    (hcut : p + 1 < leafCutoff u) : k ∈ powers u := by
  by_cases hu1 : u % 3 = 1
  · simp [powers, hu1]
    have hk11 : k < 11 := by
      by_contra hn
      have hp : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, cutoffFactor, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
  · simp [powers, hu1]
    have hk12 : k < 12 := by
      by_contra hn
      have hp : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, cutoffFactor, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega

theorem bounded_fiber_three {u : ℕ} (hu : 3931 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u) :
    ∏ p ∈ Q, pathWeight 3 p ≤ leafProduct u := by
  classical
  let raw := (powers u).map (fun j => 2 ^ j * u - 1)
  let H := raw.filter passesTrial
  have size (j : ℕ) (hj : j ∈ powers u) : 1 ≤ j := by
    unfold powers at hj
    split_ifs at hj <;> simp at hj <;> omega
  have hraw : raw.Nodup := by
    have hpow : Function.Injective (fun j : ℕ => 2 ^ j * u - 1) := by
      intro a b h
      change 2 ^ a * u - 1 = 2 ^ b * u - 1 at h
      have hm (j : ℕ) : 1 ≤ 2 ^ j * u := by
        have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact (by omega : 1 ≤ u).trans (Nat.le_mul_of_pos_left u hp)
      have heq : 2 ^ a * u = 2 ^ b * u := by
        have := hm a
        have := hm b
        omega
      exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) heq)
    apply List.Nodup.map hpow
    unfold powers
    split <;> decide
  have hH : H.Nodup := hraw.filter _
  have hsize (p : ℕ) (hp : p ∈ Q ∪ H.toFinset) : 2 ≤ p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hQ p hp).1.two_le
    have hh := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (size j hj))
    omega
  have hX : 4 ≤ leafCutoff u := by unfold leafCutoff cutoffFactor; split <;> omega
  have hmain := head_tail Q H.toFinset (pathWeight 3) (leafCutoff u) hX
    (fun p hp => by
      rw [path_eq]
      exact le_trans (by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity] : 1 ≤ 1 + 1 / (p : ℚ))
        (weight_bounds child_size cutoff_size 3 (hsize p hp)).1)
    (fun p hp => by
      rw [path_eq]
      exact (weight_bounds child_size cutoff_size 3 (hQ p hp).1.two_le).2)
    (fun p hp hsmall => by
      obtain ⟨hprime, hmod, k, hk, he⟩ := hQ p hp
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have hgt : 2017 < p := by omega
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨k, small_exponent hu hu3 hk he hmod hsmall, by omega⟩,
        trial_of_prime hprime hgt⟩)
    (fun p hp q hq hlt => by
      obtain ⟨_, hp3, j, _, he⟩ := hQ p hp
      obtain ⟨_, hq3, k, _, hf⟩ := hQ q hq
      exact spacing he hf hp3 hq3 hlt)
  rw [List.prod_toFinset _ hH] at hmain
  have hprod (J : List ℕ) :
      ((((J.map fun j => 2 ^ j * u - 1).filter passesTrial).map (pathWeight 3)).prod) =
      (J.map (headFactor u)).prod := by
    induction J with
    | nil => rfl
    | cons j J ih =>
      by_cases hp : passesTrial (2 ^ j * u - 1) = true
      · simp [headFactor, hp, ih]
      · simp [headFactor, hp, ih]
  have hhead : (H.map (pathWeight 3)).prod = ((powers u).map (headFactor u)).prod :=
    hprod (powers u)
  rw [hhead] at hmain
  exact hmain

theorem large_prime_fiber {u : ℕ} (hu : 30000 ≤ u) (hprime : u.Prime) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u) :
    ∏ p ∈ Q, pathWeight 3 p ≤ 1 + (12523 / (10000 : ℚ)) / ((u : ℚ) - 1 - 12523 / 10000) := by
  have hsmall (d : ℕ) (hd : 1 < d) (hdu : d < u) : u % d ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h3 := hsmall 3 (by decide) (by omega)
  have h5 := hsmall 5 (by decide) (by omega)
  have h7 := hsmall 7 (by decide) (by omega)
  have hhead := bounded_fiber_three (show 3931 ≤ u by omega) h3 Q hQ
  have htail := leaf_excess_le hu h3 h5 h7
  linarith only [hhead, htail]


end Erdos1052SizeEight.SimpleResidueFiber

open scoped BigOperators

namespace Erdos1052SizeEight.SimpleEightBudget

open HigherCertificate SimpleResidueLeaf SimpleEightFrontier FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem cost_cap (S : Finset ℕ) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, 11 ≤ p) (hadm : ∏ p ∈ S, atom 8 p ≤ 2101 / 2097) :
    (∀ p ∈ S, 6433 ≤ p) ∧
    (∑ p ∈ S \ fixed, reciprocal 8 p) ≤ 155706 / (1000000000 : ℚ) ∧
    (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000 := by
  classical
  have hF : ∏ p ∈ fixed, atom 8 p =
      (65538 / 65527) * (414722 / 414711) * (44479210368002 / 44479210367991 : ℚ) := by
    unfold fixed
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [atom]
  have hR := admit_sum 8 (S \ fixed) (fun p hp => hmin p (Finset.mem_sdiff.mp hp).1)
  have hcost : ∑ p ∈ S \ fixed, reciprocal 8 p ≤ 155706 / (1000000000 : ℚ) := by
    rw [← Finset.prod_sdiff hfixed (f := atom 8), hF] at hadm
    norm_num at hR hadm ⊢
    linarith
  have hminQ (p : ℕ) (hp : p ∈ S) : (11 : ℚ) ≤ p := by exact_mod_cast hmin p hp
  have hpos (p : ℕ) (hp : p ∈ S) : 0 ≤ reciprocal 8 p := by
    unfold reciprocal
    apply div_nonneg (by norm_num)
    norm_num
    linarith [hminQ p hp]
  refine ⟨?_, hcost, ?_⟩
  · intro p hp
    by_cases hh : p ∈ fixed
    · have he : p = 65537 ∨ p = 414721 ∨ p = 44479210368001 := by simpa [fixed] using hh
      omega
    · have hsingle := (Finset.single_le_sum (f := reciprocal 8)
        (fun q hq => hpos q (Finset.mem_sdiff.mp hq).1) (Finset.mem_sdiff.mpr ⟨hp, hh⟩)).trans hcost
      have hden : (0 : ℚ) < (p : ℚ) - 8 - 2 := by linarith [hminQ p hp]
      unfold reciprocal at hsingle
      have hh := (div_le_iff₀ hden).mp hsingle
      by_contra hp'
      have hpq : (p : ℚ) ≤ 6432 := by exact_mod_cast (show p ≤ 6432 by omega)
      norm_num at hh
      linarith
  · have h := (admit_sum 8 S hmin).trans hadm
    have hle := Finset.sum_le_sum (s := S) (fun (p : ℕ) hp => show
        1 / ((p : ℚ) - 1) ≤ reciprocal 8 p from by
      unfold reciprocal
      norm_num only [Nat.cast_ofNat]
      exact one_div_le_one_div_of_le (by linarith [hminQ p hp]) (by linarith))
    norm_num at h
    linarith

private def detailed (S : Finset ℕ) (u : ℕ) : Prop :=
  u ∈ S ∧ (u < 48000 ∨ u = 65537 ∨ u = 414721)

private instance (S : Finset ℕ) (u : ℕ) : Decidable (detailed S u) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

private def large (S : Finset ℕ) (u : ℕ) : Prop := u ∈ S ∧ 48000 ≤ u ∧ u ∉ fixed

private instance (S : Finset ℕ) (u : ℕ) : Decidable (large S u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def weight (S : Finset ℕ) (u : ℕ) : ℚ :=
  if detailed S u then leafProduct u - 1
  else if large S u then (12523 / 10000) / ((u : ℚ) - 1 - 12523 / 10000)
  else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

theorem weight_nonneg (S : Finset ℕ) {u : ℕ} (hu : 4538 ≤ u) (hu3 : u % 3 ≠ 0) :
    0 ≤ weight S u := by
  unfold weight
  split
  · have h := SimpleResidueFiber.bounded_fiber_three (show 3931 ≤ u by omega) hu3 ∅ (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  · have hh : (4538 : ℚ) ≤ u := by exact_mod_cast hu
    split_ifs <;> apply div_nonneg <;> linarith

private theorem point_far (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hF : p ∉ fixed) (hl : 48000 ≤ p) :
    (scale : ℚ) * weight S p ≤ 26093 ∧
    (scale : ℚ) * weight S p ≤ (12524 / 10000) * ((scale : ℚ) * reciprocal 8 p) := by
  have hd : ¬ detailed S p := by
    rintro ⟨_, h | rfl | rfl⟩
    · omega
    · exact hF (by decide)
    · exact hF (by decide)
  rw [weight, if_neg hd, if_pos (show large S p from ⟨hp, hl, hF⟩)]
  have hpq : (48000 : ℚ) ≤ p := by exact_mod_cast hl
  have hden : (0 : ℚ) < (p : ℚ) - 1 - 12523 / 10000 := by linarith
  rw [← mul_div_assoc]
  constructor
  · apply (div_le_iff₀ hden).mpr
    norm_num [scale]
    linarith
  · unfold reciprocal
    norm_num only [Nat.cast_ofNat]
    rw [mul_one_div, ← mul_div_assoc, ← mul_div_assoc]
    apply (div_le_div_iff₀ hden (show 0 < (p : ℚ) - 8 - 2 by linarith)).mpr
    norm_num [scale]
    linarith

private theorem point_near (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (hmin : 6433 ≤ p) (hsmall : p < 48000)
    (hcover : ∃ pair ∈ frontier, pair.1 * (p - 8 - 2) ≤ scale ∧ leafProduct p - 1 ≤ (pair.2 : ℚ) / scale) :
    ∃ pair ∈ frontier, (pair.1 : ℚ) ≤ (scale : ℚ) * reciprocal 8 p ∧
      (scale : ℚ) * weight S p ≤ pair.2 := by
  obtain ⟨pair, hm, hc, hw⟩ := hcover
  have hpq : (6433 : ℚ) ≤ p := by exact_mod_cast hmin
  have hh : (pair.1 : ℚ) * ((p : ℚ) - 8 - 2) ≤ scale := by
    have ht : (pair.1 : ℚ) * ((p - 8 - 2 : ℕ) : ℚ) ≤ scale := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at ht
    simpa using ht
  refine ⟨pair, hm, ?_, ?_⟩
  · rw [reciprocal, mul_one_div]
    norm_num only [Nat.cast_ofNat]
    exact (le_div_iff₀ (by linarith)).mpr hh
  · rw [weight, if_pos (show detailed S p from ⟨hp, Or.inl hsmall⟩)]
    have ht := (le_div_iff₀ (show (0 : ℚ) < scale by decide)).mp hw
    linarith

set_option maxRecDepth 20000 in
private theorem fixed_bound (S : Finset ℕ) (hfixed : fixed ⊆ S) :
    ∑ p ∈ fixed, weight S p + 1 / 5000000 ≤ (4108 : ℚ) / scale := by
  have hf : detailed S 65537 := ⟨hfixed (by decide), Or.inr (Or.inl rfl)⟩
  have hm : detailed S 414721 := ⟨hfixed (by decide), Or.inr (Or.inr rfl)⟩
  have hF := SimpleEightRounding.rounded_leaf (show 2 ≤ 65537 by decide)
  have hM := SimpleEightRounding.rounded_leaf (show 2 ≤ 414721 by decide)
  have hFnum : SimpleEightRounding.roundedLeaf 65537 ≤ 3903 * (precision / scale) := by decide +kernel
  have hMnum : SimpleEightRounding.roundedLeaf 414721 ≤ 4 * (precision / scale) := by decide +kernel
  have hF' : (precision : ℚ) * (leafProduct 65537 - 1) ≤ (390300000000000 : ℚ) :=
    hF.trans (by exact_mod_cast hFnum)
  have hM' : (precision : ℚ) * (leafProduct 414721 - 1) ≤ (400000000000 : ℚ) :=
    hM.trans (by exact_mod_cast hMnum)
  have hL : weight S 44479210368001 = (4 / (3 * 44479210368001 - 4) : ℚ) := by
    simp [weight, detailed, large, fixed]
  unfold fixed
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [weight, if_pos hf]
  change leafProduct 65537 - 1 + (weight S 414721 + weight S 44479210368001) + _ ≤ _
  rw [show weight S 414721 = leafProduct 414721 - 1 by rw [weight, if_pos hm], hL]
  norm_num [precision, scale] at hF' hM' ⊢
  linarith

theorem fixed_weight_bound (S : Finset ℕ) (hfixed : fixed ⊆ S) :
    ∑ p ∈ fixed, weight S p + 1 / 5000000 ≤ (4108 : ℚ) / scale :=
  fixed_bound S hfixed

theorem smooth_weight_bound (S U : Finset ℕ) (hcard : S.card = 8)
    (hfixed : fixed ⊆ S) (hmin : ∀ p ∈ S, 11 ≤ p)
    (hadm : ∏ p ∈ S, atom 8 p ≤ 2101 / 2097) (hprime : ∀ p ∈ S, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S)
    (hcover : ∀ p ∈ S, 6433 ≤ p → p < 48000 →
      ∃ pair ∈ frontier, pair.1 * (p - 8 - 2) ≤ scale ∧ leafProduct p - 1 ≤ (pair.2 : ℚ) / scale) :
    ∑ u ∈ U, weight S u ≤ 1926 / 10000000 := by
  classical
  obtain ⟨hfloor, hcost, hmass⟩ := cost_cap S hfixed hmin hadm
  have hlo (p : ℕ) (hp : p ∈ S) : 4538 ≤ p := (by decide : 4538 ≤ 6433).trans (hfloor p hp)
  let C : ℚ := 4 * 4538 / (3 * 4538 - 4)
  have hC : 0 ≤ C := by norm_num [C]
  have hUlower (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hlo _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h3 (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 := by
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime p hp)).mp
      (Nat.dvd_of_mod_eq_zero hh)
    have := hlo p hp
    omega
  have hcoef : 4 / 3 * (3 * ((4538 : ℕ) : ℚ) / (3 * ((4538 : ℕ) : ℚ) - 4)) = C := by norm_num [C]
  have hle (u : ℕ) (hu : 4538 ≤ u) (hn : u ∉ S) : weight S u ≤ C * (1 / (u : ℚ)) := by
    have h := xw_le (show 2 ≤ 4538 by decide) hu
    rw [hcoef] at h
    simpa [weight, detailed, large, hn] using h
  have hweights := weight_sum_le S U (weight S) C hC hprime hU
    (fun p hp => weight_nonneg S (hlo p hp) (h3 p hp))
    (fun u hu hnot => hle u (hUlower u hu) hnot)
  have hcomp := composites_small S hlo hmass
  have hfixedBudget := fixed_bound S hfixed
  have h5 : (S \ fixed).card = 5 := by
    rw [Finset.card_sdiff_of_subset hfixed, hcard]
    decide
  have hCsum : ∑ p ∈ S \ fixed, (scale : ℚ) * reciprocal 8 p ≤ 155706 := by
    rw [← Finset.mul_sum]
    norm_num [scale] at hcost ⊢
    linarith
  have hRest := SimpleEightOptimization.optimize (fun p => (scale : ℚ) * reciprocal 8 p)
    (fun p => (scale : ℚ) * weight S p) (S \ fixed) h5 hCsum (fun p hp => by
      obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
      by_cases hs : p < 48000
      · exact Or.inr (point_near S hpS (hfloor p hpS) hs (hcover p hpS (hfloor p hpS) hs))
      · exact Or.inl (point_far S hpS hpF (by omega)))
  rw [← Finset.mul_sum] at hRest
  rw [← Finset.sum_sdiff hfixed (f := weight S)] at hweights
  norm_num [C, scale] at hweights hcomp hfixedBudget hRest ⊢
  linarith


end Erdos1052SizeEight.SimpleEightBudget

namespace Erdos1052SizeEight.SimplePath

open Erdos1052SizeEight.PathEnvelope
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

theorem pruned_step_three {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * pathWeight 3 p ≤ pathWeight 3 c := by
  rw [path_eq, path_eq]
  have hcp := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
  have hpge : 2 ≤ p := by omega
  rcases parent_mem_or_large hc hcg hp hp2 hc3 hp3 hd hother with hm | hl
  · exact (mul_le_mul_of_nonneg_left
      (weight_antitone_succ child_size cutoff_size 2 hpge) (by positivity)).trans
      (weight_step_of_child hm)
  · exact (mul_le_mul_of_nonneg_left
      (weight_bounds child_size cutoff_size 3 hpge).2 (by positivity)).trans
      (weight_step_of_tail (by unfold cutoff; omega) hl)

private def cappedThree (β : ℕ → ℚ) (p : ℕ) : ℚ :=
  if 3931 ≤ p then min (β p) (pathWeight 3 p) else β p

theorem cappedThree_le (β : ℕ → ℚ) (p : ℕ) : cappedThree β p ≤ β p := by
  unfold cappedThree
  split <;> simp

theorem cappedThree_bounds (β : ℕ → ℚ) {p : ℕ} (hp : 2 ≤ p)
    (hβ : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ generic p) :
    1 + 1 / (p : ℚ) ≤ cappedThree β p ∧ cappedThree β p ≤ generic p := by
  refine ⟨?_, (cappedThree_le β p).trans hβ.2⟩
  unfold cappedThree
  split
  · rw [le_min_iff, path_eq]
    exact ⟨hβ.1, (weight_bounds child_size cutoff_size 3 hp).1⟩
  · exact hβ.1

theorem cappedThree_step_of {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1)
    (hold : (1 + 1 / (c : ℚ)) * cappedThree β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * cappedThree β p ≤ cappedThree β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  by_cases hcg : 3931 ≤ c
  · have hcp := two_mul_le hc hc2 hp hp2 hd
    have hpg : 3931 ≤ p := by omega
    have mod_three (n : ℕ) (hn : n.Prime) (hg : 3931 ≤ n)
        (h : 3 ∣ n + 1 → n = 5) : n % 3 = 1 := by
      have hneq : n ≠ 3 := by omega
      have hn3 : ¬ 3 ∣ n := fun hd =>
        hneq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hn).mp hd).symm
      have hn2 : ¬ 3 ∣ n + 1 := fun hd => by have he := h hd; omega
      omega
    have hpw : cappedThree β p ≤ pathWeight 3 p := by simp [cappedThree, hpg]
    have hs := pruned_step_three hc hcg hp hp2 (mod_three c hc hcg hc5) (mod_three p hp hpg hp5)
      hd (hother hcg)
    simpa [cappedThree, hcg, le_min_iff] using
      And.intro hold ((mul_le_mul_of_nonneg_left hpw hpos).trans hs)
  · simpa [cappedThree, hcg] using hold

end Erdos1052SizeEight.SimplePath

open scoped BigOperators

namespace Erdos1052SizeEight.SimpleEightBudget

open Erdos1052SizeEight.WeightedFiber Erdos1052SizeEight.FourthCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem simple_eight_leaves (N L : Finset ℕ)
    (hNprime : ∀ p ∈ N, p.Prime)
    (hNge : ∀ p ∈ N, 4538 ≤ p)
    (hbudget : ∀ U : Finset ℕ,
      (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) →
      ∑ u ∈ U, weight N u ≤ 1926 / 10000000)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ WeightedFiber.generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ SimplePath.pathWeight 3 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - 1926 / 10000000) := by
  classical
  let oddPart (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  have hfact (p : ℕ) (hp : p ∈ L) :
      1 ≤ (p + 1).factorization 2 ∧ p + 1 = 2 ^ (p + 1).factorization 2 * oddPart p :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hL p hp).1,
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm⟩
  let U := L.image oddPart
  have hU (u : ℕ) (hu : u ∈ U) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have h0 : p + 1 ≠ 0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 h0).ne', (hL p hp).2.2.1, fun r hr hd => ?_⟩
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two h0
    have hr2 : r ≠ 2 := by rintro rfl; exact hodd hd
    exact (hL p hp).2.2.2 r hr hr2 (hd.trans (Nat.ordCompl_dvd (p + 1) 2))
  have hUge (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hNge _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have hU3 (u : ℕ) (hu : u ∈ U) : u % 3 ≠ 0 := by
    intro h
    have hmem := (hU u hu).2.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hs := hNge 3 hmem
    omega
  apply of_fibers L oddPart β (weight N) (1926 / 10000000)
    (fun p hp => (hβ p hp).1) _ _ (hbudget U hU) (by norm_num)
  · intro u hu
    exact weight_nonneg N (hUge u hu) (hU3 u hu)
  · intro u hu
    have hF (p : ℕ) (hp : p ∈ L.filter (fun p => oddPart p = u)) :
        p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u := by
      obtain ⟨hpL, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk, hf⟩ := hfact p hpL
      exact ⟨hLprime p hpL, (hL p hpL).2.1, _, hk, he ▸ hf⟩
    have hprod : ∏ p ∈ L.filter (fun p => oddPart p = u), β p ≤
        ∏ p ∈ L.filter (fun p => oddPart p = u), SimplePath.pathWeight 3 p := by
      refine Finset.prod_le_prod (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1) (fun p hp => ?_)
      obtain ⟨_, _, k, hk, he⟩ := hF p hp
      have hg := hUge u hu
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      exact hβpath p (Finset.mem_filter.mp hp).1 (by omega)
    unfold weight
    split
    · have hb := hprod.trans (SimpleResidueFiber.bounded_fiber_three
        ((by decide : 3931 ≤ 4538).trans (hUge u hu)) (hU3 u hu) _ hF)
      linarith
    rename_i hn
    split
    · rename_i hl
      have hp : u.Prime := by
        have hN := hl.1
        exact hNprime u hN
      exact hprod.trans (SimpleResidueFiber.large_prime_fiber (by have := hl.2.1; omega) hp _ hF)
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1)
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).2)).trans ?_
      exact fiber3 ((by decide : 3 ≤ 4538).trans (hUge u hu)) (hU3 u hu) _
        (fun p hp => (hF p hp).2)


end Erdos1052SizeEight.SimpleEightBudget

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem small_mersenne_tail {q k : ℕ} (hp : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlo : 131071 ≤ q) (hhi : q < 8388607) : q = 131071 ∨ q = 524287 := by
  have h17 : 17 ≤ k := by
    by_contra h
    have hh : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  have h23 : k < 23 := by
    by_contra h
    have hh : 2 ^ 23 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  interval_cases k <;> norm_num at hk
  · exact Or.inl (by omega)
  · have he : q = 262143 := by omega
    norm_num [he] at hp
  · exact Or.inr (by omega)
  · have he : q = 1048575 := by omega
    norm_num [he] at hp
  · have he : q = 2097151 := by omega
    norm_num [he] at hp
  · have he : q = 4194303 := by omega
    norm_num [he] at hp

theorem mersenne_tail_budget (L : Finset ℕ) (hP : ∀ q ∈ L, q.Prime)
    (hM : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k) (hmin : ∀ q ∈ L, 131071 ≤ q) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (131072 / 131070 : ℚ) * (524288 / 524286) * (8388608 / 8388604) := by
  classical
  let B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let S := L.filter (fun q => q < 8388607)
  let T := L.filter (fun q => ¬ q < 8388607)
  change (∏ q ∈ L, B q) ≤ _
  have hs : S ⊆ ({131071, 524287} : Finset ℕ) := by
    intro q hq
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hM q hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using small_mersenne_tail (hP q hm) hk (hmin q hm) hlt
  have hB (q : ℕ) (hq : 2 ≤ q) : 1 ≤ B q := by
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    dsimp [B]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hprodS : ∏ q ∈ S, B q ≤ (131072 / 131070 : ℚ) * (524288 / 524286) := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := B) hs
      (fun q hq => zero_le_one.trans (hB q (by have := hmin q (Finset.mem_filter.mp hq).1; omega)))
      (fun q hq _ => hB q (by simp at hq; omega))
    rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
    norm_num [B] at h ⊢
    exact h
  have hprodT : ∏ q ∈ T, B q ≤ (8388608 / 8388604 : ℚ) := by
    have h := tail_bound T.card T 8388607 rfl (by decide)
      (fun q hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2) (fun p hp q hq hpq => by
        obtain ⟨j, hj⟩ := hM p (Finset.mem_filter.mp hp).1
        obtain ⟨k, hk⟩ := hM q (Finset.mem_filter.mp hq).1
        have hjk : j < k := by
          by_contra hn
          have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hpow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hpow
        omega)
    have he : (((8388607 : ℕ) : ℚ) + 1) / (((8388607 : ℕ) : ℚ) - 3) =
        (8388608 / 8388604 : ℚ) := by norm_num
    rw [he] at h
    exact h
  have hsplit : (∏ q ∈ S, B q) * (∏ q ∈ T, B q) = ∏ q ∈ L, B q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8388607) B
  rw [← hsplit]
  exact mul_le_mul hprodS hprodT
    (Finset.prod_nonneg fun q hq => zero_le_one.trans
      (hB q (by have := hmin q (Finset.mem_filter.mp hq).1; omega))) (by norm_num)


end Erdos1052SizeEight.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeEight.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem balance_from_leaves {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (M : ℚ)
    (hM : ∀ L : Finset ℕ, L ⊆ P → (∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k) →
      ∏ q ∈ L, β q ≤ M)
    (hfin : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * M *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine hD _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤ M := by
    refine hM _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        M := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        M) =
      ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * M *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


end Erdos1052SizeEight.WeightedFiber

namespace Erdos1052SizeEight.SimpleHighNumerics

open SimplePath PathEnvelope

private def continuation19 : ℚ := generic 240000
private def continuation1783 : ℚ := 1 + 4420 / 1000000000
private def mersenne8191 : ℚ := 1 + 183378 / 1000000000
private def mersenne131071 : ℚ := 1 + 7928 / 1000000000
private def mersenne524287 : ℚ := 1 + 2865 / 1000000000
private def remainingMersenne : ℚ := 8388608 / 8388604
private def smoothLimit : ℚ := 1926 / 10000000

theorem continuation1783_caps :
    pathWeight 2 228223 ≤ continuation1783 ∧ generic 912895 ≤ continuation1783 := by
  decide +kernel

theorem mersenne_caps : pathWeight 2 8191 ≤ mersenne8191 ∧
    pathWeight 2 131071 ≤ mersenne131071 ∧ pathWeight 2 524287 ≤ mersenne524287 := by
  decide +kernel

theorem balance_bound :
    ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) *
      (4 / 3 * (6 / 5 * (20 / 19 * continuation19))) *
      (8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783))) *
      (32 / 31 * (992 / 991 * (7928 / 7927 * generic 49955953))) *
      (mersenne8191 * mersenne131071 * mersenne524287 * remainingMersenne) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - smoothLimit))) < 2 := by
  decide +kernel


end Erdos1052SizeEight.SimpleHighNumerics

namespace Erdos1052SizeEight.SimpleParent19Screen

private def divisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 89,
   157, 163, 173, 211, 227, 263, 277, 397]

private def forbidden : List ℕ :=
  [11, 17, 23, 29, 41, 43, 47, 53, 59, 151, 181, 257, 359, 409, 439, 619, 911, 983,
   1061, 1297, 1553, 1867]

private def passes (p : ℕ) : Bool :=
  divisors.all (fun d => p % d != 0) &&
  forbidden.all (fun d => (p + 1) % d != 0) &&
  (p == 19 || (p + 1) % 5 != 0) &&
  (p == 223 || (p + 1) % 7 != 0) &&
  (p == 991 || (p + 1) % 31 != 0)

theorem allowed {p : ℕ} (hp : p.Prime) (hlarge : 1783 ≤ p)
    (hnot : ∀ d ∈ forbidden, ¬ d ∣ p + 1)
    (h5 : 5 ∣ p + 1 → p = 19) (h7 : 7 ∣ p + 1 → p = 223) (h31 : 31 ∣ p + 1 → p = 991) :
    passes p = true := by
  have hbounds : divisors.all (fun d => decide (1 < d ∧ d ≤ 397)) = true := by decide
  have hprime : divisors.all (fun d => p % d != 0) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have hc := List.all_eq_true.mp hbounds d hd
    simp only [decide_eq_true_eq] at hc
    apply bne_iff_ne.mpr
    intro he
    have hcases := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have hsv : forbidden.all (fun d => (p + 1) % d != 0) = true := by
    exact List.all_eq_true.mpr fun d hd =>
      bne_iff_ne.mpr fun he => hnot d hd (Nat.dvd_of_mod_eq_zero he)
  simp only [passes, hprime, hsv, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  exact ⟨⟨or_iff_not_imp_right.mpr (fun hd => h5 (Nat.dvd_of_mod_eq_zero (not_not.mp hd))),
    or_iff_not_imp_right.mpr (fun hd => h7 (Nat.dvd_of_mod_eq_zero (not_not.mp hd)))⟩,
    or_iff_not_imp_right.mpr (fun hd => h31 (Nat.dvd_of_mod_eq_zero (not_not.mp hd)))⟩

private def test (r : ℕ) : Bool :=
  decide (6316 ≤ r) || !(passes r && passes (38 * r - 1)) || (r == 6073 || r == 6121)

private def chunk (j : ℕ) : Bool :=
  (List.range 32).all fun i => test (2497 + 2 * (32 * j + i))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
theorem all_chunks (j : ℕ) (hj : j < 60) : chunk j = true := by
  interval_cases j <;> decide +kernel

theorem two_candidates {r : ℕ} (hlo : 2497 ≤ r) (hhi : r < 6316) (hodd : r % 2 = 1)
    (hr : passes r = true) (hp : passes (38 * r - 1) = true) :
    r = 6073 ∨ r = 6121 := by
  let i := (r - 2497) / 2
  let j := i / 32
  let s := i % 32
  have hh : r = 2497 + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < 60 := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have ht := List.all_eq_true.mp (all_chunks j hj) s (List.mem_range.mpr hs)
  change test (2497 + 2 * (32 * j + s)) = true at ht
  rw [← hh] at ht
  simpa [test, hr, hp, Bool.or_eq_true, show ¬6316 ≤ r by omega] using ht

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

set_option maxHeartbeats 1000000 in
theorem parent_candidates {p : ℕ} (hp : p.Prime) (hlo : 67753 ≤ p) (hhi : p < 240000)
    (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1) (hp3 : p % 3 = 1)
    (hpass : passes p = true)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r)
    (hsmall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 →
      r < 6316 → passes r = true ∧ r % 3 = 1) :
    p = 230773 ∨ p = 232597 := by
  obtain ⟨e, m, hodd, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 19) hd
  norm_num at he
  have hm19 : ¬ 19 ∣ m := by
    rintro ⟨d, hm⟩
    apply hsq
    exact ⟨2 * 2 ^ e * d, by rw [he, hm]; ring⟩
  have hdiv : m ∣ p + 1 := ⟨38 * 2 ^ e, by rw [he]; ring⟩
  have hmSmall : m < 6316 := by
    have hx := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
    omega
  by_cases hm1 : m = 1
  · simp only [hm1, mul_one] at he
    have hel : 11 ≤ e := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 10 by omega)
      norm_num at hx
      omega
    have heh : e < 13 := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
      norm_num at hx
      omega
    interval_cases e <;> norm_num at he
    · omega
    · have hp' : p = 155647 := by omega
      subst p
      norm_num at hp
  obtain ⟨r, t, hr, hr2, hmt, ht⟩ := odd_prime_factor hodd hm1
  have hrdm : r ∣ m := ⟨t, hmt⟩
  have hr19 : r ≠ 19 := fun h => hm19 (h ▸ hrdm)
  have hrd := hrdm.trans hdiv
  have hrlo : 1783 ≤ r := by rcases hmin r hr hr2 hr19 hrd with h | h <;> omega
  have ht1 : t = 1 := by
    by_contra ht1
    have hto : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp heven) ⟨r, by rw [hmt, mul_comm]⟩))
    obtain ⟨s, l, hs, hs2, htl, hl⟩ := odd_prime_factor hto ht1
    have hstd : s ∣ t := ⟨l, htl⟩
    have hsdm := hstd.trans (show t ∣ m from ⟨r, by rw [hmt, mul_comm]⟩)
    have hs19 : s ≠ 19 := fun h => hm19 (h ▸ hsdm)
    have hslo : 1783 ≤ s := by rcases hmin s hs hs2 hs19 (hsdm.trans hdiv) with h | h <;> omega
    have hsl := Nat.le_of_dvd (show 0 < t by omega) hstd
    have hprod := Nat.mul_le_mul hrlo (hslo.trans hsl)
    norm_num at hprod
    rw [← hmt] at hprod
    omega
  have hm : m = r := by simpa [ht1] using hmt
  have hrhi : r < 6316 := by rwa [hm] at hmSmall
  have hgood := hsmall r hr hr2 hr19 hrd hrhi
  have hes : e < 2 := by
    by_contra! h
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hx
    have hmul := Nat.mul_le_mul hx hrlo
    norm_num at hmul
    rw [hm] at he
    omega
  rw [hm] at he
  interval_cases e <;> norm_num at he
  · rcases hmin r hr hr2 hr19 hrd with rfl | hrlo'
    · have hp' : p = 67753 := by omega
      subst p
      norm_num at hp
    · have hp' : p = 38 * r - 1 := by omega
      have hodd' : r % 2 = 1 := by rw [hm] at hodd; exact Nat.odd_iff.mp hodd
      rcases two_candidates hrlo' hrhi hodd' hgood.1 (hp' ▸ hpass) with rfl | rfl <;>
        norm_num at he <;> omega
  · omega

theorem small_path_caps :
    FourthCertificate.pathWeight 2 230773 ≤ FourthCertificate.generic 240000 ∧
      FourthCertificate.pathWeight 2 232597 ≤ FourthCertificate.generic 240000 := by
  decide +kernel



end Erdos1052SizeEight.SimpleParent19Screen

namespace Erdos1052SizeEight.SimpleParent1783

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

theorem candidates {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1)
    (hd : 1783 ∣ p + 1) (hsq : ¬ 1783 * 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1783 ≤ r) :
    p = 228223 ∨ 912895 ≤ p := by
  have hlo := T1783w hp hd hsq hmin
  by_cases hbig : 912895 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨e, m, ho, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 1783) hd
  norm_num at he
  have hm : m = 1 := by
    by_contra h
    obtain ⟨r, t, hr, hr2, rfl, ht⟩ := odd_prime_factor ho h
    have hrd : r ∣ p + 1 := ⟨3566 * (2 ^ e * t), by rw [he]; ring⟩
    have hge := hmin r hr hr2 hrd
    have hle : 1783 ≤ 2 ^ e * (r * t) :=
      hge.trans ((Nat.le_mul_of_pos_right r ht).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow (n := e))))
    omega
  rw [hm, mul_one] at he
  have hel : 6 ≤ e := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 5 by omega)
    norm_num at hle
    omega
  have heh : e < 8 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hle
    omega
  interval_cases e <;> norm_num at he <;> omega


end Erdos1052SizeEight.SimpleParent1783

open scoped BigOperators

namespace Erdos1052SizeEight.SimpleMersenneBound

open WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def small : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}

theorem small_mem {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k)
    (hlt : p < 8388607) : p ∈ small := by
  by_cases h₁ : p < 8191
  · have h := mersenne_small hp hk h₁
    rcases h with rfl | rfl | rfl | rfl <;> decide
  by_cases h₂ : p < 131071
  · have h := mersenne_small7 hp hk h₂
    have he : p = 8191 := by omega
    subst p
    decide
  have h := small_mersenne_tail hp hk (by omega) hlt
  rcases h with rfl | rfl <;> decide

theorem tail_factor (L : Finset ℕ) (hM : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hmin : ∀ p ∈ L, 8388607 ≤ p) :
    ∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (8388608 / 8388604 : ℚ) := by
  have h := tail_bound L.card L 8388607 rfl (by decide) hmin (fun p hp q hq hpq => by
    obtain ⟨j, hj⟩ := hM p hp
    obtain ⟨k, hk⟩ := hM q hq
    have hjk : j < k := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ k by omega)
    rw [pow_succ] at hpow
    omega)
  refine h.trans_eq ?_
  norm_num

theorem product_bound (L : Finset ℕ) (β c : ℕ → ℚ)
    (hP : ∀ p ∈ L, p.Prime) (hM : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hB : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hcap : ∀ p ∈ L, p ∈ small → β p ≤ c p)
    (hc : ∀ p ∈ small, 1 ≤ c p) :
    (∏ p ∈ L, β p) ≤ (∏ p ∈ small, c p) * (8388608 / 8388604 : ℚ) := by
  classical
  let S := L.filter (fun p => p < 8388607)
  let T := L.filter (fun p => ¬ p < 8388607)
  have hsub : S ⊆ small := fun p hp => by
    obtain ⟨hL, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hM p hL
    exact small_mem (hP p hL) hk hlt
  have hhead : (∏ p ∈ S, β p) ≤ ∏ p ∈ small, c p := by
    refine (Finset.prod_le_prod
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hcap p (Finset.mem_filter.mp hp).1 (hsub hp))).trans ?_
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (hc p (hsub hp))) (fun p hp _ => hc p hp)
  have htail : (∏ p ∈ T, β p) ≤ (8388608 / 8388604 : ℚ) := by
    refine (Finset.prod_le_prod
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).2)).trans ?_
    exact tail_factor T (fun p hp => hM p (Finset.mem_filter.mp hp).1)
      (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hsplit : (∏ p ∈ S, β p) * ∏ p ∈ T, β p = ∏ p ∈ L, β p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => p < 8388607) β
  rw [← hsplit]
  exact mul_le_mul hhead htail (Finset.prod_nonneg fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hc p hp))


end Erdos1052SizeEight.SimpleMersenneBound

open scoped BigOperators

namespace Erdos1052SizeEight.SimpleAbundanceFloor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- A finite set of forced simple primes excludes every further simple prime below
the explicit floor given by its two products. -/
theorem free_prime_floor {m K K' : ℕ} {P A : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : 0 < K) (hKK : K ≤ K')
    (hE : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : A ⊆ P) {p k : ℕ} (hp : p ∈ P) (hfree : p ∉ A)
    (hbound : 2 * (k - 1) * (∏ r ∈ A, r) ≤ k * (∏ r ∈ A, (r + 1))) :
    k ≤ p := by
  classical
  have hab := S_abund hP hK hKK hE (Finset.insert_subset hp hA)
  rw [Finset.prod_insert hfree, Finset.prod_insert hfree] at hab
  let a := ∏ r ∈ A, (r + 1)
  let b := ∏ r ∈ A, r
  change (p + 1) * a < 2 * (p * b) at hab
  change 2 * (k - 1) * b ≤ k * a at hbound
  have hb : 0 < b := Finset.prod_pos fun r hr => (hP r (hA hr)).1.pos
  have hδ : a < 2 * b := by
    by_contra! h
    have h' := Nat.mul_le_mul_right p h
    nlinarith only [h', hab, Nat.zero_le a]
  by_contra! hlt
  have hle : p ≤ k - 1 := Nat.le_sub_one_of_lt hlt
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hmono := Nat.mul_le_mul_right (k - 1 - p) (Nat.le_of_lt hδ)
  have he := Nat.sub_add_cancel hle
  nlinarith only [hab, hbound, hk, hmono, he]

private def smallSimple : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 7927}

theorem smallSimple_witness :
    2 * (2497 - 1) * (∏ r ∈ smallSimple, r) ≤ 2497 * (∏ r ∈ smallSimple, (r + 1)) := by
  decide

private def forced4231 : Finset ℕ :=
  {3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 8461, 16381, 16921, 131071}

private def forced4261 : Finset ℕ :=
  {3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 8521, 16381, 17041, 131071, 136351}

theorem witness4231 :
    2 * (30823 - 1) * (∏ r ∈ forced4231, r) ≤ 30823 * (∏ r ∈ forced4231, (r + 1)) := by
  decide

theorem witness4261 :
    2 * (37939 - 1) * (∏ r ∈ forced4261, r) ≤ 37939 * (∏ r ∈ forced4261, (r + 1)) := by
  decide


end Erdos1052SizeEight.SimpleAbundanceFloor

open scoped BigOperators

namespace Erdos1052SizeEight.TerminalBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open SimpleHighNumerics PathEnvelope

theorem node_simple_eight {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 6400 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, SimpleEightBudget.weight N u ≤ 1926 / 10000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 6400).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : SimpleAbundanceFloor.smallSimple ⊆ P := by
    intro x hx
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have mod3 (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : p % 3 = 1 := by
    have hdiv : ¬ 3 ∣ p := fun h => by
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp h
      omega
    have hnext : ¬ 3 ∣ p + 1 := fun h => by have := T3 p hp h; omega
    omega
  have hpass (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : SimpleParent19Screen.passes p = true := by
    apply SimpleParent19Screen.allowed (hP p hp).1 hlarge _ (T5 p hp) (T7 p hp) (T31 p hp)
    intro d hd hdp
    have hrList : d.Prime ∧ d ≠ 2 ∧ d < 1899 ∧ d ∉ SimpleAbundanceFloor.smallSimple := by
      simp only [SimpleParent19Screen.forbidden, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [SimpleAbundanceFloor.smallSimple]
    obtain ⟨hdp', hd2, hdlt, hdnA⟩ := hrList
    have hdP := S1 d hdp' hd2 (big_notMem hNb (by omega)) p hp hdp
    apply hdnA
    have hh := hcat d hdP hdlt
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * continuation19)) else
      if p = 5 then 6 / 5 * (20 / 19 * continuation19) else
      if p = 19 then 20 / 19 * continuation19 else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) else
      if p = 223 then 224 / 223 * (1784 / 1783 * continuation1783) else
      if p = 1783 then 1784 / 1783 * continuation1783 else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (generic 49955953)) else
      if p = 7927 then 7928 / 7927 * (generic 49955953) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * continuation19)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b5 : β 5 = 6 / 5 * (20 / 19 * continuation19) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b19 : β 19 = 20 / 19 * continuation19 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * continuation1783) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b1783 : β 1783 = 1784 / 1783 * continuation1783 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (generic 49955953)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b7927 : β 7927 = 7928 / 7927 * (generic 49955953) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b127 : β 127 = 1 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  let γ := SimplePath.cappedThree β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    SimplePath.cappedThree_bounds β (hP p hp).1.two_le (hB p hp)
  have hpath3 (p : ℕ) (hp : 3931 ≤ p) : γ p ≤ SimplePath.pathWeight 3 p := by
    simp [γ, SimplePath.cappedThree, hp]
  have hpathcap (p : ℕ) (hp : 3931 ≤ p) : γ p ≤ SimplePath.pathWeight 2 p := by
    exact (hpath3 p hp).trans (by
      rw [SimplePath.path_eq, SimplePath.path_eq]
      exact weight_antitone_succ SimplePath.child_size SimplePath.cutoff_size 2 (by omega))
  have hstep (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) :
      (1 + 1 / (c : ℚ)) * γ p ≤ β c := by
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [show γ 5 = β 5 by norm_num [γ, SimplePath.cappedThree], b3, b5]
      norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [show γ 19 = β 19 by norm_num [γ, SimplePath.cappedThree], b5, b19]
      norm_num
    by_cases e19 : c = 19
    · subst e19
      have hmins (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr19 : r ≠ 19)
          (hrd : r ∣ p + 1) : r = 1783 ∨ 2497 ≤ r := by
        by_cases hrN : r ∈ N
        · exact Or.inr ((by decide : 2497 ≤ 6400).trans (hNz r hrN))
        have hrP := S1 r hr hr2 hrN p hp hrd
        have hrl := hmin r hr hr2 hrN hrd
        by_cases hmA : r ∈ SimpleAbundanceFloor.smallSimple
        swap
        · exact Or.inr (SimpleAbundanceFloor.free_prime_floor hP (K_pos hN hK) hKK1 E
            hA hrP hmA SimpleAbundanceFloor.smallSimple_witness)
        simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hmA
        rcases hmA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · have he := T31 p hp hrd
          norm_num [he] at hd
        · have he := T223 p hp hrd
          norm_num [he] at hd
        · have he := T991p p hp hrd
          norm_num [he] at hd
        · exact Or.inl rfl
        · exact Or.inr (by decide)
      have hsq := S4b 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp
      have hge : 67753 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd hsq
        (by decide : 67753 + 1 ≤ 2 * 19 * 1783)
        (fun r hr hr2 hr19 hrd => by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega)
        (fun e he => pure_parent_19 (hP p hp).1
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => h607 (heq ▸ hp)) he)
      have hγ : γ p ≤ continuation19 := by
        by_cases hlarge : 240000 ≤ p
        · exact (hg p hp).2.trans (generic_antitone (by decide) hlarge)
        have hdc := SimpleParent19Screen.parent_candidates (hP p hp).1 hge (by omega) hd hsq
          (mod3 p hp (by omega)) (hpass p hp (by omega)) hmins
          (fun r hr hr2 hr19 hrd hrlt => by
            have hrN : r ∉ N := fun h => by have := hNz r h; omega
            have hrP := S1 r hr hr2 hrN p hp hrd
            have hlow : 1783 ≤ r := by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega
            exact ⟨hpass r hrP hlow, mod3 r hrP hlow⟩)
        rcases hdc with rfl | rfl
        · exact ((hpathcap 230773 (by decide)).trans SimpleParent19Screen.small_path_caps.1)
        · exact ((hpathcap 232597 (by decide)).trans SimpleParent19Screen.small_path_caps.2)
      rw [b19]
      rw [show (1 + 1 / ((19 : ℕ) : ℚ)) = 20 / 19 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [show γ 223 = β 223 by norm_num [γ, SimplePath.cappedThree], b7, b223]
      norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [show γ 1783 = β 1783 by norm_num [γ, SimplePath.cappedThree], b223, b1783]
      norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge := SimpleParent1783.candidates (hP p hp).1
        (mod3 p hp (by have := two_mul_le (hP 1783 hc).1 (hP 1783 hc).2 (hP p hp).1 (hP p hp).2 hd; omega))
        hd (S4b 1783 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNz r hrN; omega
          else hmin r hr hr2 hrN hrd)
      have hγ : γ p ≤ continuation1783 := by
        rcases hge with rfl | hge
        · exact (hpathcap 228223 (by decide)).trans continuation1783_caps.1
        · exact ((hg p hp).2.trans (generic_antitone (by decide) hge)).trans continuation1783_caps.2
      rw [b1783]
      rw [show (1 + 1 / ((1783 : ℕ) : ℚ)) = 1784 / 1783 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [show γ 991 = β 991 by norm_num [γ, SimplePath.cappedThree], b31, b991]
      norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991]
      rw [show (1 + 1 / ((991 : ℕ) : ℚ)) = 992 / 991 by norm_num]
      exact mul_le_mul_of_nonneg_left ((SimplePath.cappedThree_le β 7927).trans_eq b7927) (by norm_num)
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 49955953 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 7927) hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (by decide : 49955953 + 1 ≤ 2 * 7927 * 3151) (fun r hr hr2 _ hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 3151 ≤ 6400).trans (hNz r hrN)
          · exact (by decide : 3151 ≤ 7927).trans (hmin r hr hr2 hrN hrd))
        (fun e he => pure_parent_7927 (hP p hp).1 he)
      rw [b7927]
      exact step_ge (t := 49955953) (by norm_num) hge (hg p hp).2 (by norm_num [generic])
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]
    exact (mul_le_mul_of_nonneg_left (hg p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  let cM (p : ℕ) : ℚ := if p = 8191 then mersenne8191 else if p = 131071 then mersenne131071
    else if p = 524287 then mersenne524287 else β p
  let M := (∏ p ∈ SimpleMersenneBound.small, cM p) * remainingMersenne
  have hcM (p : ℕ) (hp : p ∈ SimpleMersenneBound.small) : 1 ≤ cM p := by
    simp only [SimpleMersenneBound.small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [cM, b3, b7, b31, b127, mersenne8191, mersenne131071, mersenne524287,
        continuation19, continuation1783, generic]
  have hcap (p : ℕ) : γ p ≤ cM p := by
    dsimp [cM]
    split_ifs with h₁ h₂ h₃
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.1
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.1
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.2
    · exact SimplePath.cappedThree_le β p
  refine WeightedFiber.balance_from_leaves hP hN hK hKr hNb (1926 / 10000000)
    (by norm_num) E hm T3 γ ?_ hg ?_ M ?_ ?_
  · intro L hLP hL
    apply SimpleEightBudget.simple_eight_leaves N L
      (fun p hp => (hN p hp).1)
      (fun p hp => (by decide : 4538 ≤ 6400).trans (hNz p hp)) hD
      (fun p hp => (hP p (hLP hp)).1) hL γ
    · intro p hp
      have hx := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hx.1, hx.2⟩
    · intro p _ hpg
      exact hpath3 p hpg
  · intro p hp c hc hd hmin _
    apply SimplePath.cappedThree_step_of (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2
      hd (hstep p hp c hc hd hmin) (T3 p hp) (T3 c hc)
    intro hcg r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact (by decide : 3931 ≤ 6400).trans (hNz r hrN)
    · exact hcg.trans (hmin r hr hr2 hrN hrd)
  · intro L hLP hLm
    exact SimpleMersenneBound.product_bound L γ cM (fun p hp => (hP p (hLP hp)).1) hLm
      (fun p hp => ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans (hg p (hLP hp)).1, (hg p (hLP hp)).2⟩)
      (fun p _ _ => hcap p) hcM
  · have hEq : M = β 3 * β 7 * β 31 * β 127 *
        (mersenne8191 * mersenne131071 * mersenne524287 * remainingMersenne) := by
      unfold M SimpleMersenneBound.small
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      norm_num [cM] <;> ring
    rw [hEq, b3, b7, b31, b127]
    simpa only [mul_one, mul_assoc, smoothLimit] using balance_bound


end Erdos1052SizeEight.TerminalBounds

open scoped BigOperators

namespace Erdos1052SizeEight.TerminalBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open Erdos1052SizeEight.WeightedFiber

open Erdos1052SizeEight.HigherCertificate

theorem eight_impossible_of_simple
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : S.card = 8) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hsimple : 7927 ∣ n ∧ 7927 ∉ S)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hcover : ∀ p ∈ S, 6433 ≤ p → p < 48000 →
      ∃ pair ∈ SimpleEightFrontier.frontier, pair.1 * (p - 8 - 2) ≤ scale ∧
        SimpleResidueLeaf.leafProduct p - 1 ≤ (pair.2 : ℚ) / scale) :
    False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (p := 2) (n := n)
    ((by decide : 1 ≤ 48).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2100) (hq2 : q ≠ 2) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
    intro q hq hlt
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    exact (hsmall q hqp hqn hlt).resolve_left hq2
  have n607 : 607 ∉ P := by
    intro hx
    obtain ⟨hp, _, hd, _⟩ := (hmem 607).mp hx
    have hc := hsmall 607 hp hd (by norm_num)
    norm_num at hc
  have m7927 : 7927 ∈ P :=
    (hmem 7927).mpr ⟨by norm_num, by decide, hsimple.1, hsimple.2⟩
  have h61 : ¬ 61 ∣ n := by
    intro h61
    have hh := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at hh
  have hL := Erdos1052.TerminalBounds.force_large_prime h hS hadm1 hadm2 ha32 ha5 h61
  have hFmem := (hS 65537).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_65537, by decide, hF⟩
  have hMmem := (hS 414721).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_414721, by decide, hM⟩
  have hfixed : fixed ⊆ S := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hmin : ∀ p ∈ S, S.card + 3 ≤ p := fun p hp => (hadm1 p hp).2
  have hAtom (p : ℕ) : atom S.card p = ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) := by
    unfold atom
    congr 1
    ring
  have hadm' : ∏ p ∈ S, atom S.card p ≤ 2101 / 2097 := by
    simpa only [hAtom] using hadm2
  have hmin8 : ∀ p ∈ S, 11 ≤ p := by simpa only [hcard] using hmin
  have hadm8 : ∏ p ∈ S, atom 8 p ≤ 2101 / 2097 := by simpa only [hcard] using hadm'
  have hlow := (SimpleEightBudget.cost_cap S hfixed hmin8 hadm8).1
  exact node_simple_eight hP hNS hK hKr hKK1
    (fun p hp => (by decide : 6400 ≤ 6433).trans (hlow p hp))
    (fun U hU => SimpleEightBudget.smooth_weight_bound S U hcard hfixed hmin8 hadm8
      (fun p hp => (hNS p hp).1) hU hcover)
    E hm T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 m7927 hsimple.2 n607


end Erdos1052SizeEight.TerminalBounds

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j < 18) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_18 (j : ℕ) (hlo : 18 ≤ j) (hhi : j < 36) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_36 (j : ℕ) (hlo : 36 ≤ j) (hhi : j < 54) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_54 (j : ℕ) (hlo : 54 ≤ j) (hhi : j < 72) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_72 (j : ℕ) (hlo : 72 ≤ j) (hhi : j < 90) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_90 (j : ℕ) (hlo : 90 ≤ j) (hhi : j < 108) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_108 (j : ℕ) (hlo : 108 ≤ j) (hhi : j < 126) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_126 (j : ℕ) (hlo : 126 ≤ j) (hhi : j < 144) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_144 (j : ℕ) (hlo : 144 ≤ j) (hhi : j < 162) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_162 (j : ℕ) (hlo : 162 ≤ j) (hhi : j < 180) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_180 (j : ℕ) (hlo : 180 ≤ j) (hhi : j < 198) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_198 (j : ℕ) (hlo : 198 ≤ j) (hhi : j < 216) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_216 (j : ℕ) (hlo : 216 ≤ j) (hhi : j < 234) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_234 (j : ℕ) (hlo : 234 ≤ j) (hhi : j < 252) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_252 (j : ℕ) (hlo : 252 ≤ j) (hhi : j < 270) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_270 (j : ℕ) (hlo : 270 ≤ j) (hhi : j < 288) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_288 (j : ℕ) (hlo : 288 ≤ j) (hhi : j < 306) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_306 (j : ℕ) (hlo : 306 ≤ j) (hhi : j < 324) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_324 (j : ℕ) (hlo : 324 ≤ j) (hhi : j < 342) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_342 (j : ℕ) (hlo : 342 ≤ j) (hhi : j < 360) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_360 (j : ℕ) (hlo : 360 ≤ j) (hhi : j < 378) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_378 (j : ℕ) (hlo : 378 ≤ j) (hhi : j < 396) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_396 (j : ℕ) (hlo : 396 ≤ j) (hhi : j < 414) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_414 (j : ℕ) (hlo : 414 ≤ j) (hhi : j < 432) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_432 (j : ℕ) (hlo : 432 ≤ j) (hhi : j < 450) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_450 (j : ℕ) (hlo : 450 ≤ j) (hhi : j < 468) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_468 (j : ℕ) (hlo : 468 ≤ j) (hhi : j < 486) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_486 (j : ℕ) (hlo : 486 ≤ j) (hhi : j < 504) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_504 (j : ℕ) (hlo : 504 ≤ j) (hhi : j < 522) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_522 (j : ℕ) (hlo : 522 ≤ j) (hhi : j < 540) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_540 (j : ℕ) (hlo : 540 ≤ j) (hhi : j < 558) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_558 (j : ℕ) (hlo : 558 ≤ j) (hhi : j < 576) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_576 (j : ℕ) (hlo : 576 ≤ j) (hhi : j < 594) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_594 (j : ℕ) (hlo : 594 ≤ j) (hhi : j < 612) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_612 (j : ℕ) (hlo : 612 ≤ j) (hhi : j < 630) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_630 (j : ℕ) (hlo : 630 ≤ j) (hhi : j < 648) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_648 (j : ℕ) (hlo : 648 ≤ j) (hhi : j < 650) :
    SimpleEightRounding.roundedChunk frontier 8 6433 j = true := by
  rw [← EightFastTrial.fast_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeEight.SimpleEightFrontier

namespace Erdos1052SizeEight.SimpleEightFrontier

open SimpleEightRounding SimpleResidueLeaf
open HigherCertificate (scale)

theorem all_chunks (j : ℕ) (hj : j < 650) :
    roundedChunk frontier 8 6433 j = true := by
  by_cases h18 : j < 18
  · exact block_0 j (by omega) h18
  by_cases h36 : j < 36
  · exact block_18 j (by omega) h36
  by_cases h54 : j < 54
  · exact block_36 j (by omega) h54
  by_cases h72 : j < 72
  · exact block_54 j (by omega) h72
  by_cases h90 : j < 90
  · exact block_72 j (by omega) h90
  by_cases h108 : j < 108
  · exact block_90 j (by omega) h108
  by_cases h126 : j < 126
  · exact block_108 j (by omega) h126
  by_cases h144 : j < 144
  · exact block_126 j (by omega) h144
  by_cases h162 : j < 162
  · exact block_144 j (by omega) h162
  by_cases h180 : j < 180
  · exact block_162 j (by omega) h180
  by_cases h198 : j < 198
  · exact block_180 j (by omega) h198
  by_cases h216 : j < 216
  · exact block_198 j (by omega) h216
  by_cases h234 : j < 234
  · exact block_216 j (by omega) h234
  by_cases h252 : j < 252
  · exact block_234 j (by omega) h252
  by_cases h270 : j < 270
  · exact block_252 j (by omega) h270
  by_cases h288 : j < 288
  · exact block_270 j (by omega) h288
  by_cases h306 : j < 306
  · exact block_288 j (by omega) h306
  by_cases h324 : j < 324
  · exact block_306 j (by omega) h324
  by_cases h342 : j < 342
  · exact block_324 j (by omega) h342
  by_cases h360 : j < 360
  · exact block_342 j (by omega) h360
  by_cases h378 : j < 378
  · exact block_360 j (by omega) h378
  by_cases h396 : j < 396
  · exact block_378 j (by omega) h396
  by_cases h414 : j < 414
  · exact block_396 j (by omega) h414
  by_cases h432 : j < 432
  · exact block_414 j (by omega) h432
  by_cases h450 : j < 450
  · exact block_432 j (by omega) h450
  by_cases h468 : j < 468
  · exact block_450 j (by omega) h468
  by_cases h486 : j < 486
  · exact block_468 j (by omega) h486
  by_cases h504 : j < 504
  · exact block_486 j (by omega) h504
  by_cases h522 : j < 522
  · exact block_504 j (by omega) h522
  by_cases h540 : j < 540
  · exact block_522 j (by omega) h540
  by_cases h558 : j < 558
  · exact block_540 j (by omega) h558
  by_cases h576 : j < 576
  · exact block_558 j (by omega) h576
  by_cases h594 : j < 594
  · exact block_576 j (by omega) h594
  by_cases h612 : j < 612
  · exact block_594 j (by omega) h612
  by_cases h630 : j < 630
  · exact block_612 j (by omega) h630
  by_cases h648 : j < 648
  · exact block_630 j (by omega) h648
  exact block_648 j (by omega) hj

theorem covers {p : ℕ} (hprime : p.Prime) (hl : 6433 ≤ p) (hu : p < 48000) :
    ∃ pair ∈ frontier, pair.1 * (p - 8 - 2) ≤ scale ∧ leafProduct p - 1 ≤ (pair.2 : ℚ) / scale := by
  have ho : p % 2 = 1 := by rcases hprime.eq_two_or_odd with h | h <;> omega
  exact of_rounded_chunk (blocks := 650) all_chunks hprime.two_le hl (by omega)
    ho (by decide) hu (SimplePath.trial_of_prime hprime (by omega))


end Erdos1052SizeEight.SimpleEightFrontier

open scoped BigOperators

namespace Erdos1052SizeEight.TerminalBounds

theorem eight_impossible
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : S.card = 8) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hsimple : 7927 ∣ n ∧ 7927 ∉ S)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) : False := by
  exact eight_impossible_of_simple h hS hadm1 hadm2 hcard hF hM ha32 ha5
    hsimple h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall
    (fun p hp hl hu => SimpleEightFrontier.covers ((hS p).mp hp).1 hl hu)


end Erdos1052SizeEight.TerminalBounds

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 4 ≤ S.card →
    (7927 ∣ n ∧ 7927 ∉ S) → S.card = 5 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 4 ≤ S.card →
    (7927 ∣ n ∧ 7927 ∉ S) → 6 ≤ S.card → S.card ≤ 7 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
    hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 hM hcardlo hsimple hlo hhi
  by_cases he : S.card = 8
  · exact (Erdos1052SizeEight.TerminalBounds.eight_impossible h hS hadm1 hadm2 he hF hM ha32 ha5
      hsimple h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall).elim
  by_cases hf : S.card = 5
  · exact (hA n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
      hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 hM hcardlo hsimple hf).trans (le_max_left _ _)
  · have h6 : 6 ≤ S.card := Nat.succ_le_of_lt (lt_of_le_of_ne hlo (Ne.symm hf))
    have hcard7 : S.card ≤ 7 := Nat.le_of_lt_succ (lt_of_le_of_ne hhi he)
    exact (hB n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
      hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 hM hcardlo hsimple h6 hcard7).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1_H2_R1
