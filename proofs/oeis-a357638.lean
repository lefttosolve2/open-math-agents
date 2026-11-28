import OMAStatements.S_oeis_a357638

-- Problem: A357638: Palindromic columns of the skew-alternating partition triangle
-- Upstream: statements/oeis-a357638.lean (declaration OMA.S_oeis_a357638.main)
-- Credit: @umarsxlim

namespace OMA.S_oeis_a357638
open Finset PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology Topology
noncomputable section

private def partSign (i : ℕ) : ℤ := if positive i then 1 else -1

private def partSkew (k : ℕ) : ℤ := ∑ i ∈ range k, partSign i

private lemma partSkew_eq (k : ℕ) :
    partSkew k = if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partSkew, Finset.sum_range_succ, ← partSkew, ih]
    unfold partSign positive
    have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;>
      simp [h, show (k + 1) % 4 = (k % 4 + 1) % 4 by omega]

private lemma sum_range_multiset_countP (n : ℕ) (s : Multiset ℕ) (hs : ∀ k ∈ s, k ≤ n) :
    (∑ i ∈ range n, partSign i * (s.countP (i < ·) : ℤ)) = (s.map partSkew).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ n := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ k ∈ s, k ≤ n := fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    simp only [Multiset.map_cons, Multiset.sum_cons, ← ih hs']
    have hsplit : ∀ i ∈ range n,
        partSign i * ((Multiset.countP (i < ·) (a ::ₘ s) : ℕ) : ℤ) =
        (if i < a then partSign i else 0) + partSign i * (s.countP (i < ·) : ℤ) := by
      intro i _
      by_cases h : i < a <;> simp [h, mul_add, add_comm]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter]
    have hfilt : (range n).filter (· < a) = range a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, partSkew]

private lemma skew_eq_sum_parts {n : ℕ} (p : n.Partition) :
    skew p = (p.parts.map partSkew).sum := by
  have hle : ∀ k ∈ p.parts, k ≤ n := fun k hk => by
    have h1 := Multiset.le_sum_of_mem hk
    rw [p.parts_sum] at h1
    exact h1
  have hskew : skew p = ∑ i ∈ range n, partSign i * (p.parts.countP (i < ·) : ℤ) := by
    unfold skew rowLen partSign
    refine Finset.sum_congr rfl fun i _ => ?_
    cases positive i <;> simp
  rw [hskew]
  exact sum_range_multiset_countP n p.parts hle

private def c (k : ℕ) : ℕ :=
  if k % 4 = 0 then k / 2 else 2 * (k / 4) + 1

private lemma two_mul_c (k : ℕ) : 2 * (c k : ℤ) = (k : ℤ) + partSkew k := by
  rw [partSkew_eq, c]
  split_ifs <;> omega

private lemma c_pos {k : ℕ} (hk : 0 < k) : 0 < c k := by unfold c; split_ifs <;> omega
private lemma c_le_self {k : ℕ} (hk : 0 < k) : c k ≤ k := by unfold c; split_ifs <;> omega
private lemma self_le_three_mul_c {k : ℕ} (_hk : 0 < k) : k ≤ 3 * c k := by unfold c; split_ifs <;> omega
private lemma c_eq_self_iff {k : ℕ} (hk : 0 < k) : c k = k ↔ k = 1 := by unfold c; split_ifs <;> omega

private lemma two_mul_sum_c {n : ℕ} (p : n.Partition) :
    2 * ((p.parts.map c).sum : ℤ) = (n : ℤ) + skew p := by
  have hgen : ∀ s : Multiset ℕ,
      2 * ((s.map c).sum : ℤ) = (s.sum : ℤ) + (s.map partSkew).sum := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
      have h := two_mul_c a
      omega
  have h := hgen p.parts
  rw [p.parts_sum, ← skew_eq_sum_parts] at h
  exact h

private lemma skew_iff_sum_c {n j : ℕ} (p : n.Partition) :
    skew p = 2 * (j : ℤ) - n ↔ (p.parts.map c).sum = j := by
  have h := two_mul_sum_c p
  omega

private lemma sum_c_le_sum (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    (s.map c).sum ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := c_le_self (hs a (Multiset.mem_cons_self a s))
    have h2 := ih fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    omega

private lemma sum_le_three_mul_sum_c (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    s.sum ≤ 3 * (s.map c).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := self_le_three_mul_c (hs a (Multiset.mem_cons_self a s))
    have h2 := ih fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    omega

private lemma part1 (j n : ℕ) (h : n < j ∨ 3 * j < n) : T n j = 0 := by
  unfold T
  have : IsEmpty (Fiber n j) := ⟨fun ⟨p, hp⟩ => by
    have hc : (p.parts.map c).sum = j := (skew_iff_sum_c p).mp hp
    have hpos : ∀ k ∈ p.parts, 0 < k := fun k hk => p.parts_pos hk
    have h1 := sum_c_le_sum p.parts hpos
    have h2 := sum_le_three_mul_sum_c p.parts hpos
    rw [p.parts_sum, hc] at h1 h2
    omega⟩
  simp [Nat.card]

private def flip (k : ℕ) : ℕ :=
  if k % 4 = 1 then k + 2 else if k % 4 = 3 then k - 2 else k

private lemma flip_pos {k : ℕ} (hk : 0 < k) : 0 < flip k := by unfold flip; split_ifs <;> omega
private lemma flip_flip {k : ℕ} (hk : 0 < k) : flip (flip k) = k := by unfold flip; split_ifs <;> omega
private lemma c_flip {k : ℕ} (hk : 0 < k) : c (flip k) = c k := by unfold flip c; split_ifs <;> omega
private lemma add_flip {k : ℕ} (hk : 0 < k) : k + flip k = 4 * c k := by unfold flip c; split_ifs <;> omega

private lemma sum_add_sum_flip (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    s.sum + (s.map flip).sum = 4 * (s.map c).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := add_flip (hs a (Multiset.mem_cons_self a s))
    have h2 := ih fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    omega

private lemma map_flip_c (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    (s.map flip).map c = s.map c := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun k hk => c_flip (hs k hk)

private lemma map_flip_flip (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    (s.map flip).map flip = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl fun k hk => flip_flip (hs k hk)

private def flipFiber {n j : ℕ} (hn : n ≤ 4 * j) (x : Fiber n j) : Fiber (4 * j - n) j :=
  ⟨{ parts := x.1.parts.map flip
     parts_pos := by
       intro k hk
       rcases Multiset.mem_map.mp hk with ⟨a, ha, rfl⟩
       exact flip_pos (x.1.parts_pos ha)
     parts_sum := by
       have hc : (x.1.parts.map c).sum = j := (skew_iff_sum_c x.1).mp x.2
       have hsum := sum_add_sum_flip x.1.parts (fun k hk => x.1.parts_pos hk)
       rw [x.1.parts_sum, hc] at hsum
       omega },
   by
     rw [skew_iff_sum_c, map_flip_c x.1.parts (fun k hk => x.1.parts_pos hk)]
     exact (skew_iff_sum_c x.1).mp x.2⟩

private lemma part3 (j n : ℕ) (hn : n ≤ 4 * j) : T n j = T (4 * j - n) j := by
  unfold T
  have hsub : 4 * j - (4 * j - n) = n := by omega
  refine Nat.card_congr
    { toFun := flipFiber hn
      invFun := fun y =>
        ⟨{ parts := y.1.parts.map flip
           parts_pos := by
             intro k hk
             rcases Multiset.mem_map.mp hk with ⟨a, ha, rfl⟩
             exact flip_pos (y.1.parts_pos ha)
           parts_sum := by
             have hc : (y.1.parts.map c).sum = j := (skew_iff_sum_c y.1).mp y.2
             have hsum := sum_add_sum_flip y.1.parts (fun k hk => y.1.parts_pos hk)
             rw [y.1.parts_sum, hc] at hsum
             omega },
         by
           rw [skew_iff_sum_c, map_flip_c y.1.parts (fun k hk => y.1.parts_pos hk)]
           exact (skew_iff_sum_c y.1).mp y.2⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact map_flip_flip p.parts (fun k hk => p.parts_pos hk)
      right_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact map_flip_flip p.parts (fun k hk => p.parts_pos hk) }

private lemma all_eq_one_of_sum_c_eq_sum (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k)
    (heq : (s.map c).sum = s.sum) : ∀ k ∈ s, k = 1 := by
  induction s using Multiset.induction with
  | empty => intro k hk; cases hk
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ k ∈ s, 0 < k := fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    simp only [Multiset.map_cons, Multiset.sum_cons] at heq
    have h1 := c_le_self ha
    have h2 := sum_c_le_sum s hs'
    have hca : c a = a := by omega
    have hcs : (s.map c).sum = s.sum := by omega
    intro k hk
    rcases Multiset.mem_cons.mp hk with rfl | hk'
    · exact (c_eq_self_iff ha).mp hca
    · exact ih hs' hcs k hk'

private lemma multiset_eq_replicate_of_all_eq (s : Multiset ℕ) (a : ℕ) (h : ∀ k ∈ s, k = a) :
    s = Multiset.replicate (Multiset.card s) a := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    have hb : b = a := h b (Multiset.mem_cons_self b s)
    have hs : ∀ k ∈ s, k = a := fun k hk => h k (Multiset.mem_cons_of_mem hk)
    subst hb
    rw [Multiset.card_cons, Multiset.replicate_succ]
    exact congrArg (b ::ₘ ·) (ih hs)

private lemma T_diag (j : ℕ) : T j j = 1 := by
  unfold T
  let ones : Fiber j j :=
    ⟨{ parts := Multiset.replicate j 1
       parts_pos := by
         intro k hk
         rw [Multiset.mem_replicate] at hk
         omega
       parts_sum := by simp },
     by
       rw [skew_iff_sum_c]
       have hc1 : c 1 = 1 := by decide
       simp [hc1]⟩
  have : Unique (Fiber j j) :=
    { default := ones
      uniq := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        apply Nat.Partition.ext
        have hc : (p.parts.map c).sum = j := (skew_iff_sum_c p).mp hp
        have hall : ∀ k ∈ p.parts, k = 1 :=
          all_eq_one_of_sum_c_eq_sum p.parts (fun k hk => p.parts_pos hk) (by rw [p.parts_sum, hc])
        have hrep := multiset_eq_replicate_of_all_eq p.parts 1 hall
        have hsum := p.parts_sum
        rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        rw [hrep, hsum] }
  exact Nat.card_unique

private lemma part2 (j : ℕ) : T j j = 1 ∧ T (3 * j) j = 1 := by
  refine ⟨T_diag j, ?_⟩
  rw [part3 j (3 * j) (by omega), show 4 * j - 3 * j = j by omega]
  exact T_diag j

/-! ## Part 4: Generating function identity -/

private def geom (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun d => if r ∣ d then 1 else 0

private lemma coeff_geom (r d : ℕ) :
    coeff d (geom r) = if r ∣ d then 1 else 0 :=
  PowerSeries.coeff_mk d _

private lemma one_sub_X_pow_inv {r : ℕ} (hr : 0 < r) :
    (1 - (X : ℚ⟦X⟧) ^ r)⁻¹ = geom r := by
  have hcc : constantCoeff (1 - (X : ℚ⟦X⟧) ^ r) ≠ 0 := by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega)]
    norm_num
  rw [PowerSeries.inv_eq_iff_mul_eq_one hcc]
  ext d
  rw [mul_sub, mul_one, map_sub, mul_comm (geom r) (X ^ r),
    PowerSeries.coeff_X_pow_mul', coeff_geom, coeff_geom, PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have hnotle : ¬ r ≤ 0 := by omega
    simp [hnotle]
  · simp only [hd0, ↓reduceIte]
    by_cases hle : r ≤ d
    · simp only [hle, ↓reduceIte]
      have hdvd : r ∣ d ↔ r ∣ d - r := by
        constructor
        · rintro ⟨m, hm⟩
          cases m with
          | zero => omega
          | succ m =>
            refine ⟨m, ?_⟩
            rw [Nat.mul_succ] at hm
            omega
        · rintro ⟨m, hm⟩
          exact ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
      by_cases h : r ∣ d
      · simp [h, hdvd.mp h]
      · simp [h, mt hdvd.mpr h]
    · simp only [hle, ↓reduceIte]
      have hndvd : ¬ r ∣ d := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp [hndvd]

private lemma factor_eq_prod_geom (i : ℕ) :
    factor i = geom (c (4 * i + 1)) * geom (c (4 * i + 2)) *
      geom (c (4 * i + 3)) * geom (c (4 * i + 4)) := by
  unfold factor
  rw [one_sub_X_pow_inv (by omega), one_sub_X_pow_inv (by omega)]
  have hc1 : c (4 * i + 1) = 2 * i + 1 := by unfold c; split_ifs <;> omega
  have hc2 : c (4 * i + 2) = 2 * i + 1 := by unfold c; split_ifs <;> omega
  have hc3 : c (4 * i + 3) = 2 * i + 1 := by unfold c; split_ifs <;> omega
  have hc4 : c (4 * i + 4) = 2 * i + 2 := by unfold c; split_ifs <;> omega
  rw [hc1, hc2, hc3, hc4]
  ring

private lemma prod_factor_eq_prod_geom (j : ℕ) :
    ∏ i ∈ range j, factor i = ∏ k ∈ Icc 1 (4 * j), geom (c k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, factor_eq_prod_geom j]
    have hset : Icc 1 (4 * (j + 1)) =
        insert (4 * j + 4) (insert (4 * j + 3)
          (insert (4 * j + 2) (insert (4 * j + 1) (Icc 1 (4 * j))))) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset]
    rw [Finset.prod_insert (by simp)]
    rw [Finset.prod_insert (by simp)]
    rw [Finset.prod_insert (by simp)]
    rw [Finset.prod_insert (by simp)]
    ring

private def IsUnitUpTo (d : ℕ) (f : ℚ⟦X⟧) : Prop :=
  coeff 0 f = 1 ∧ ∀ m, 1 ≤ m → m ≤ d → coeff m f = 0

private lemma isUnitUpTo_one (d : ℕ) : IsUnitUpTo d 1 :=
  ⟨by simp, fun m hm _ => by rw [PowerSeries.coeff_one]; simp [show m ≠ 0 by omega]⟩

private lemma isUnitUpTo_mul {d : ℕ} {f g : ℚ⟦X⟧}
    (hf : IsUnitUpTo d f) (hg : IsUnitUpTo d g) : IsUnitUpTo d (f * g) := by
  constructor
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hf.1, hg.1, mul_one]
  · intro m hm hmd
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 0
    · have h2 : 1 ≤ p.2 := by omega
      have h2' : p.2 ≤ d := by omega
      rw [hg.2 p.2 h2 h2', mul_zero]
    · have h1' : 1 ≤ p.1 := by omega
      have h1'' : p.1 ≤ d := by omega
      rw [hf.2 p.1 h1' h1'', zero_mul]

private lemma isUnitUpTo_geom {d r : ℕ} (hr : d < r) : IsUnitUpTo d (geom r) := by
  constructor
  · simp [coeff_geom]
  · intro m hm hmd
    rw [coeff_geom, if_neg]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private lemma isUnitUpTo_factor {d i : ℕ} (hi : d ≤ i) : IsUnitUpTo d (factor i) := by
  rw [factor_eq_prod_geom]
  have h1 : d < c (4 * i + 1) := by unfold c; split_ifs <;> omega
  have h2 : d < c (4 * i + 2) := by unfold c; split_ifs <;> omega
  have h3 : d < c (4 * i + 3) := by unfold c; split_ifs <;> omega
  have h4 : d < c (4 * i + 4) := by unfold c; split_ifs <;> omega
  exact isUnitUpTo_mul
    (isUnitUpTo_mul (isUnitUpTo_mul (isUnitUpTo_geom h1) (isUnitUpTo_geom h2))
      (isUnitUpTo_geom h3))
    (isUnitUpTo_geom h4)

private lemma isUnitUpTo_prod_factor {d : ℕ} (t : Finset ℕ) (ht : ∀ i ∈ t, d ≤ i) :
    IsUnitUpTo d (∏ i ∈ t, factor i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using isUnitUpTo_one d
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitUpTo_mul
      (isUnitUpTo_factor (ht a (Finset.mem_insert_self a s)))
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))

private lemma coeff_mul_of_isUnitUpTo {d : ℕ} (A P : ℚ⟦X⟧) (hP : IsUnitUpTo d P) :
    coeff d (A * P) = coeff d A := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (d, 0)]
  · rw [hP.1, mul_one]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp2 : 1 ≤ p.2 := by
      by_contra h
      have h0 : p.2 = 0 := by omega
      have h1 : p.1 = d := by omega
      exact hne (Prod.ext h1 h0)
    have hp2' : p.2 ≤ d := by omega
    rw [hP.2 p.2 hp2 hp2', mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr (by omega))

private lemma coeff_prod_factor_eq_of_subset {d : ℕ} {s : Finset ℕ} (hs : range d ⊆ s) :
    coeff d (∏ i ∈ s, factor i) = coeff d (∏ i ∈ range d, factor i) := by
  classical
  have hunion : range d ∪ (s \ range d) = s := Finset.union_sdiff_of_subset hs
  have hdisj : Disjoint (range d) (s \ range d) := Finset.disjoint_sdiff
  rw [← hunion, Finset.prod_union hdisj]
  refine coeff_mul_of_isUnitUpTo _ _ (isUnitUpTo_prod_factor (s \ range d) ?_)
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_range] at hi
  omega

private lemma coeff_tprod_factor (j : ℕ) :
    coeff j (∏' i : ℕ, factor i) = coeff j (∏ i ∈ range j, factor i) := by
  let F : ℚ⟦X⟧ := PowerSeries.mk fun d => coeff d (∏ i ∈ range d, factor i)
  have hprod : HasProd factor F := by
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := range d) fun s hs => ?_
    rw [coeff_prod_factor_eq_of_subset hs, PowerSeries.coeff_mk]
  rw [hprod.tprod_eq, PowerSeries.coeff_mk]

private abbrev WtFuns (S : Finset ℕ) (d : ℕ) :=
  { f : ℕ → ℕ // (∀ k, k ∉ S → f k = 0) ∧ ∑ k ∈ S, f k * c k = d }

private lemma finite_wtFuns (S : Finset ℕ) (d : ℕ) (hS : ∀ k ∈ S, 0 < c k) :
    Finite (WtFuns S d) := by
  let emb : WtFuns S d → (S → Fin (d + 1)) := fun f x =>
    ⟨f.1 x.1, by
      have h1 : f.1 x.1 * c x.1 ≤ ∑ k ∈ S, f.1 k * c k :=
        Finset.single_le_sum (f := fun k => f.1 k * c k) (fun _ _ => Nat.zero_le _) x.2
      have h2 : 1 ≤ c x.1 := hS x.1 x.2
      have h3 : f.1 x.1 ≤ f.1 x.1 * c x.1 := Nat.le_mul_of_pos_right _ h2
      rw [f.2.2] at h1
      omega⟩
  refine Finite.of_injective emb fun f g hfg => ?_
  apply Subtype.ext
  funext k
  by_cases hk : k ∈ S
  · have hval := congrArg (fun φ => (φ ⟨k, hk⟩).1) hfg
    exact hval
  · rw [f.2.1 k hk, g.2.1 k hk]

private lemma wtFuns_heq {S : Finset ℕ} {v1 v2 : ℕ} (hv : v1 = v2)
    (x : WtFuns S v1) (y : WtFuns S v2) (hval : x.1 = y.1) : HEq x y := by
  subst hv
  exact heq_of_eq (Subtype.ext hval)

private lemma fiber_heq {n1 n2 j : ℕ} (hn : n1 = n2)
    (x : Fiber n1 j) (y : Fiber n2 j) (hparts : x.1.parts = y.1.parts) : HEq x y := by
  subst hn
  exact heq_of_eq (Subtype.ext (Nat.Partition.ext hparts))

private lemma coeff_prod_geom_eq_card_wtFuns (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < c k) :
    ∀ d : ℕ, coeff d (∏ k ∈ S, geom (c k)) = (Nat.card (WtFuns S d) : ℚ) := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro d
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte]
      have : Unique (WtFuns ∅ 0) :=
        { default := ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
          uniq := fun ⟨f, hf, _⟩ => by
            apply Subtype.ext
            funext k
            exact hf k (Finset.notMem_empty k) }
      rw [Nat.card_unique, Nat.cast_one]
    · simp only [hd, ↓reduceIte]
      have : IsEmpty (WtFuns ∅ d) := ⟨fun ⟨_, _, hsum⟩ => by simp at hsum; exact hd hsum.symm⟩
      simp [Nat.card]
  | insert a S ha ih =>
    have ha_pos : 0 < c a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ k ∈ S, 0 < c k := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    intro d
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    have hsum_eq :
        (∑ p ∈ antidiagonal d, coeff p.1 (geom (c a)) * coeff p.2 (∏ k ∈ S, geom (c k))) =
        ∑ p ∈ (antidiagonal d).filter (fun p => c a ∣ p.1), (Nat.card (WtFuns S p.2) : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_geom, ih hS' p.2]
      by_cases hdiv : c a ∣ p.1 <;> simp [hdiv]
    rw [hsum_eq, ← Nat.cast_sum]
    congr 1
    let idx := (antidiagonal d).filter (fun p => c a ∣ p.1)
    have hbij : WtFuns (insert a S) d ≃ Σ p : idx, WtFuns S p.1.2 :=
      { toFun := fun f =>
          let u := f.1 a * c a
          let v := ∑ k ∈ S, f.1 k * c k
          have huv : u + v = d := by
            have hsum := f.2.2
            rw [Finset.sum_insert ha] at hsum
            exact hsum
          ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr huv, ⟨f.1 a, by ring⟩⟩⟩,
           ⟨Function.update f.1 a 0,
            fun k hk => by
              by_cases hka : k = a
              · subst hka; simp
              · rw [Function.update_of_ne hka]
                exact f.2.1 k (by simp [hka, hk]),
            by
              refine Eq.trans (Finset.sum_congr rfl fun k hk => ?_) rfl
              have hka : k ≠ a := fun h => ha (h ▸ hk)
              rw [Function.update_of_ne hka]⟩⟩
        invFun := fun ⟨⟨⟨u, v⟩, hp⟩, g⟩ =>
          have hp' := Finset.mem_filter.mp hp
          have huv : u + v = d := Finset.mem_antidiagonal.mp hp'.1
          have hdiv : c a ∣ u := hp'.2
          ⟨Function.update g.1 a (u / c a),
           fun k hk => by
             have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a S)
             have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
             rw [Function.update_of_ne hka]
             exact g.2.1 k hkS,
           by
             rw [Finset.sum_insert ha, Function.update_self, Nat.div_mul_cancel hdiv]
             have hSsum : ∑ k ∈ S, Function.update g.1 a (u / c a) k * c k =
                 ∑ k ∈ S, g.1 k * c k := by
               refine Finset.sum_congr rfl fun k hk => ?_
               have hka : k ≠ a := fun h => ha (h ▸ hk)
               rw [Function.update_of_ne hka]
             rw [hSsum, g.2.2, huv]⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext k
          by_cases hka : k = a
          · subst hka
            simp [Nat.mul_div_cancel _ ha_pos]
          · simp [Function.update_of_ne hka]
        right_inv := fun ⟨⟨⟨u, v⟩, hp⟩, g⟩ => by
          have hp' := Finset.mem_filter.mp hp
          have hdiv : c a ∣ u := hp'.2
          have hga : g.1 a = 0 := g.2.1 a ha
          have hu_eq : Function.update g.1 a (u / c a) a * c a = u := by
            rw [Function.update_self, Nat.div_mul_cancel hdiv]
          have hv_eq : ∑ k ∈ S, Function.update g.1 a (u / c a) k * c k = v := by
            calc ∑ k ∈ S, Function.update g.1 a (u / c a) k * c k
                = ∑ k ∈ S, g.1 k * c k := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hka : k ≠ a := fun h => ha (h ▸ hk)
                  rw [Function.update_of_ne hka]
              _ = v := g.2.2
          refine Sigma.ext (Subtype.ext (Prod.ext hu_eq hv_eq)) ?_
          refine wtFuns_heq hv_eq _ _ ?_
          funext k
          by_cases hka : k = a
          · subst hka; simp [hga]
          · simp [Function.update_of_ne hka] }
    have : ∀ p : idx, Finite (WtFuns S p.1.2) := fun p => finite_wtFuns S p.1.2 hS'
    rw [Nat.card_congr hbij, Nat.card_sigma]
    rw [Finset.sum_coe_sort idx (fun p => Nat.card (WtFuns S p.2))]

private lemma multiset_count_sum_replicate (S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (∑ k ∈ S, Multiset.replicate (f k) k).count x = if x ∈ S then f x else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hxa : x = a
    · subst hxa
      simp [ha]
    · have hax : a ≠ x := Ne.symm hxa
      simp [hxa, hax]

private lemma multiset_eq_sum_replicate (S : Finset ℕ) (s : Multiset ℕ) (hs : ∀ k ∈ s, k ∈ S) :
    ∑ k ∈ S, Multiset.replicate (s.count k) k = s := by
  ext x
  rw [multiset_count_sum_replicate]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    symm
    exact Multiset.count_eq_zero.mpr fun h => hx (hs x h)

private lemma multiset_map_sum_eq_sum_count (S : Finset ℕ) (s : Multiset ℕ) (g : ℕ → ℕ)
    (hs : ∀ k ∈ s, k ∈ S) :
    (s.map g).sum = ∑ k ∈ S, s.count k * g k := by
  conv_lhs => rw [← multiset_eq_sum_replicate S s hs]
  classical
  have hgen : ∀ (T : Finset ℕ) (f : ℕ → ℕ),
      ((∑ k ∈ T, Multiset.replicate (f k) k).map g).sum = ∑ k ∈ T, f k * g k := by
    intro T f
    induction T using Finset.induction with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add,
        Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, ih, Finset.sum_insert ha]
  exact hgen S (fun k => s.count k)

private lemma sum_T_eq_card_wtFuns (j : ℕ) :
    ∑ n ∈ range (3 * j + 1), T n j = Nat.card (WtFuns (Icc 1 (4 * j)) j) := by
  let S := Icc 1 (4 * j)
  have hSpos : ∀ k ∈ S, 0 < k := fun k hk => by
    simp only [S, mem_Icc] at hk; omega
  have hbij : (Σ n : Fin (3 * j + 1), Fiber n.1 j) ≃ WtFuns S j :=
    { toFun := fun ⟨⟨n, hn⟩, ⟨p, hp⟩⟩ =>
        ⟨fun k => p.parts.count k,
         fun k hk => by
           exact Multiset.count_eq_zero.mpr fun hmem => by
             have h1 : 0 < k := p.parts_pos hmem
             have h2 : k ≤ n := by
               have := Multiset.le_sum_of_mem hmem
               rw [p.parts_sum] at this
               exact this
             exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
         by
           have hmem : ∀ k ∈ p.parts, k ∈ S := fun k hk => by
             have h1 : 0 < k := p.parts_pos hk
             have h2 : k ≤ n := by
               have := Multiset.le_sum_of_mem hk
               rw [p.parts_sum] at this
               exact this
             exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
           rw [← multiset_map_sum_eq_sum_count S p.parts c hmem]
           exact (skew_iff_sum_c p).mp hp⟩
      invFun := fun f =>
        let M : Multiset ℕ := ∑ k ∈ S, Multiset.replicate (f.1 k) k
        have hM_pos : ∀ x ∈ M, 0 < x := fun x hx => by
          have hcnt : 0 < M.count x := Multiset.count_pos.mpr hx
          rw [multiset_count_sum_replicate] at hcnt
          by_cases hxS : x ∈ S
          · exact hSpos x hxS
          · simp [hxS] at hcnt
        have hM_sum : M.sum = ∑ k ∈ S, f.1 k * k := by
          have h := multiset_map_sum_eq_sum_count S M id (fun x hx => by
            have hcnt : 0 < M.count x := Multiset.count_pos.mpr hx
            rw [multiset_count_sum_replicate] at hcnt
            by_cases hxS : x ∈ S
            · exact hxS
            · simp [hxS] at hcnt)
          simp only [Multiset.map_id', id_eq] at h
          rw [h]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [multiset_count_sum_replicate, if_pos hk]
        have hM_c : (M.map c).sum = j := by
          have h := multiset_map_sum_eq_sum_count S M c (fun x hx => by
            have hcnt : 0 < M.count x := Multiset.count_pos.mpr hx
            rw [multiset_count_sum_replicate] at hcnt
            by_cases hxS : x ∈ S
            · exact hxS
            · simp [hxS] at hcnt)
          rw [h, ← f.2.2]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [multiset_count_sum_replicate, if_pos hk]
        have hM_le : M.sum ≤ 3 * j := by
          have h := sum_le_three_mul_sum_c M hM_pos
          rw [hM_c] at h
          exact h
        ⟨⟨M.sum, by omega⟩,
         ⟨{ parts := M
            parts_pos := fun hx => hM_pos _ hx
            parts_sum := rfl },
          (skew_iff_sum_c _).mpr hM_c⟩⟩
      left_inv := fun ⟨⟨n, hn⟩, ⟨p, hp⟩⟩ => by
        have hmem : ∀ k ∈ p.parts, k ∈ S := fun k hk => by
          have h1 : 0 < k := p.parts_pos hk
          have h2 : k ≤ n := by
            have := Multiset.le_sum_of_mem hk
            rw [p.parts_sum] at this
            exact this
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hM : ∑ k ∈ S, Multiset.replicate (p.parts.count k) k = p.parts :=
          multiset_eq_sum_replicate S p.parts hmem
        have hn_eq : (∑ k ∈ S, Multiset.replicate (p.parts.count k) k).sum = n := by
          rw [hM, p.parts_sum]
        refine Sigma.ext (Fin.ext hn_eq) ?_
        exact fiber_heq hn_eq _ _ hM
      right_inv := fun f => by
        apply Subtype.ext
        funext x
        dsimp only
        rw [multiset_count_sum_replicate]
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx, f.2.1 x hx] }
  have : ∀ n : Fin (3 * j + 1), Finite (Fiber n.1 j) := fun _ => inferInstance
  rw [← Nat.card_congr hbij, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun n => Nat.card (Fiber n j))]
  rfl

private lemma part4 (j : ℕ) :
    ((∑ n ∈ range (3 * j + 1), T n j) : ℚ) = coeff j (∏' i : ℕ, factor i) := by
  rw [coeff_tprod_factor, prod_factor_eq_prod_geom]
  rw [coeff_prod_geom_eq_card_wtFuns (Icc 1 (4 * j)) (fun k hk => by
    rw [mem_Icc] at hk; exact c_pos (by omega))]
  rw [← Nat.cast_sum, sum_T_eq_card_wtFuns]

end
end OMA.S_oeis_a357638

theorem OMA.solution : type_of% @OMA.S_oeis_a357638.main :=
  ⟨OMA.S_oeis_a357638.part1, OMA.S_oeis_a357638.part2,
   OMA.S_oeis_a357638.part3, OMA.S_oeis_a357638.part4⟩
