import OMAStatements.S_mo_265781

open OMA.S_mo_265781 Filter Topology
open scoped BigOperators Matrix

namespace OMA_mo_265781

/-! ### Part 1: Finite expectation and probability on `Sample n` -/

private noncomputable def weight (n : ℕ) (p : ℝ) (G : Sample n) : ℝ :=
  ∏ e : Edge n, if G e then p else 1 - p

private noncomputable def E (n : ℕ) (p : ℝ) (f : Sample n → ℝ) : ℝ :=
  ∑ G : Sample n, weight n p G * f G

private lemma weight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Sample n) :
    0 ≤ weight n p G := by
  unfold weight
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs <;> linarith

private lemma sum_prod_sample {n : ℕ} (g : Edge n → Bool → ℝ) :
    ∑ G : Sample n, ∏ e : Edge n, g e (G e) =
      ∏ e : Edge n, (g e true + g e false) := by
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]

private lemma sum_weight (n : ℕ) (p : ℝ) : ∑ G : Sample n, weight n p G = 1 := by
  unfold weight
  rw [sum_prod_sample (fun _ b => if b then p else 1 - p)]
  simp

private lemma E_prod_subset {n : ℕ} (p : ℝ) (S : Finset (Edge n)) (h : Edge n → Bool → ℝ) :
    E n p (fun G => ∏ e ∈ S, h e (G e)) =
      ∏ e ∈ S, (p * h e true + (1 - p) * h e false) := by
  unfold E weight
  have hrew : ∀ G : Sample n,
      (∏ e : Edge n, if G e then p else 1 - p) * (∏ e ∈ S, h e (G e)) =
        ∏ e : Edge n, ((if G e then p else 1 - p) * (if e ∈ S then h e (G e) else 1)) := by
    intro G
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hrew]
  rw [sum_prod_sample (fun e b => (if b then p else 1 - p) * (if e ∈ S then h e b else 1))]
  have hfac :
      ∏ e : Edge n,
        ((if true then p else 1 - p) * (if e ∈ S then h e true else 1) +
          (if false then p else 1 - p) * (if e ∈ S then h e false else 1)) =
      ∏ e : Edge n, if e ∈ S then p * h e true + (1 - p) * h e false else 1 := by
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ S <;> simp [he]
  rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]

private lemma E_const {n : ℕ} (p c : ℝ) : E n p (fun _ => c) = c := by
  unfold E
  rw [← Finset.sum_mul, sum_weight, one_mul]

private lemma E_add {n : ℕ} (p : ℝ) (f g : Sample n → ℝ) :
    E n p (fun G => f G + g G) = E n p f + E n p g := by
  unfold E
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma E_sum {n : ℕ} {ι : Type*} (p : ℝ) (s : Finset ι) (f : ι → Sample n → ℝ) :
    E n p (fun G => ∑ i ∈ s, f i G) = ∑ i ∈ s, E n p (f i) := by
  unfold E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma E_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Sample n → ℝ}
    (hf : ∀ G, 0 ≤ f G) : 0 ≤ E n p f := by
  unfold E
  exact Finset.sum_nonneg fun G _ => mul_nonneg (weight_nonneg hp0 hp1 G) (hf G)

private lemma E_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : Sample n → ℝ}
    (hfg : ∀ G, f G ≤ g G) : E n p f ≤ E n p g := by
  unfold E
  exact Finset.sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (hfg G) (weight_nonneg hp0 hp1 G)

private lemma prob_eq_E {n : ℕ} (p : ℝ) (ev : Sample n → Prop) [DecidablePred ev] :
    probability n p ev = E n p (fun G => if ev G then (1 : ℝ) else 0) := by
  unfold probability E weight
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases hG : ev G <;> simp [hG]

private lemma prob_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ev : Sample n → Prop) :
    0 ≤ probability n p ev := by
  classical
  rw [prob_eq_E]
  exact E_nonneg hp0 hp1 fun G => by split_ifs <;> norm_num

private lemma prob_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ev : Sample n → Prop) :
    probability n p ev ≤ 1 := by
  classical
  rw [prob_eq_E]
  calc E n p (fun G => if ev G then (1 : ℝ) else 0)
      ≤ E n p (fun _ => 1) := E_mono hp0 hp1 fun G => by split_ifs <;> norm_num
    _ = 1 := E_const p 1

private lemma prob_compl {n : ℕ} (p : ℝ) (ev : Sample n → Prop) :
    probability n p ev + probability n p (fun G => ¬ ev G) = 1 := by
  classical
  rw [prob_eq_E, prob_eq_E, ← E_add]
  have h1 : (fun G => (if ev G then (1 : ℝ) else 0) + (if ¬ ev G then (1 : ℝ) else 0)) =
      fun _ => 1 := by
    funext G
    by_cases hG : ev G <;> simp [hG]
  rw [h1, E_const]

private lemma prob_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ev1 ev2 : Sample n → Prop} (h : ∀ G, ev1 G → ev2 G) :
    probability n p ev1 ≤ probability n p ev2 := by
  classical
  rw [prob_eq_E, prob_eq_E]
  refine E_mono hp0 hp1 fun G => ?_
  by_cases h1 : ev1 G
  · simp [h1, h G h1]
  · simp [h1]; split_ifs <;> norm_num

private lemma prob_or_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ev1 ev2 : Sample n → Prop) :
    probability n p (fun G => ev1 G ∨ ev2 G) ≤ probability n p ev1 + probability n p ev2 := by
  classical
  rw [prob_eq_E, prob_eq_E, prob_eq_E, ← E_add]
  refine E_mono hp0 hp1 fun G => ?_
  by_cases h1 : ev1 G <;> by_cases h2 : ev2 G <;> simp [h1, h2]

private lemma prob_exists_le_sum {n : ℕ} {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ι → Sample n → Prop) :
    probability n p (fun G => ∃ i : ι, P i G) ≤ ∑ i : ι, probability n p (P i) := by
  classical
  simp_rw [prob_eq_E]
  rw [← E_sum]
  refine E_mono hp0 hp1 fun G => ?_
  by_cases h : ∃ i : ι, P i G
  · obtain ⟨i0, hi0⟩ := h
    rw [if_pos ⟨i0, hi0⟩]
    calc (1 : ℝ) = (if P i0 G then (1 : ℝ) else 0) := by simp [hi0]
      _ ≤ ∑ i : ι, (if P i G then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun i => if P i G then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i0)
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

private lemma markov {n : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    {f : Sample n → ℝ} (hf : ∀ G, 0 ≤ f G) :
    probability n p (fun G => t ≤ f G) ≤ E n p f / t := by
  classical
  rw [le_div_iff₀ ht, prob_eq_E]
  have hmul : E n p (fun G => if t ≤ f G then (1 : ℝ) else 0) * t =
      E n p (fun G => if t ≤ f G then t else 0) := by
    unfold E
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun G _ => ?_
    dsimp only
    split_ifs <;> ring
  rw [hmul]
  refine E_mono hp0 hp1 fun G => ?_
  by_cases hG : t ≤ f G
  · simp [hG]
  · simp [hG, hf G]

/-! ### Part 2: Centered edge indicators and product moments -/

private def edgeOf {n : ℕ} (i j : Fin n) (h : i ≠ j) : Edge n :=
  if hlt : i < j then ⟨(i, j), hlt⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

private def otherEndpoint {n : ℕ} (i : Fin n) (e : Edge n) : Fin n :=
  if e.1.1 = i then e.1.2 else e.1.1

private lemma otherEndpoint_edgeOf {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    otherEndpoint i (edgeOf i j h) = j := by
  unfold otherEndpoint edgeOf
  by_cases hlt : i < j
  · simp [hlt]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simp [hlt, ne_of_lt hji]

private lemma edgeOf_symm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    edgeOf i j h = edgeOf j i h.symm := by
  unfold edgeOf
  by_cases hlt : i < j
  · have hnot : ¬ j < i := not_lt_of_gt hlt
    simp [hlt, hnot]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simp [hlt, hji]

private lemma edgeOf_endpoints {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ((edgeOf i j h).1.1 = i ∧ (edgeOf i j h).1.2 = j) ∨
      ((edgeOf i j h).1.1 = j ∧ (edgeOf i j h).1.2 = i) := by
  unfold edgeOf
  by_cases hlt : i < j
  · left; simp [hlt]
  · right; simp [hlt]

private lemma adjacent_eq_sample_edgeOf {n : ℕ} (G : Sample n) {i j : Fin n} (h : i ≠ j) :
    adjacent G i j = G (edgeOf i j h) := by
  unfold adjacent edgeOf
  by_cases hlt : i < j
  · simp [hlt]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) h.symm
    simp [hlt, hji]

private lemma adjacent_self {n : ℕ} (G : Sample n) (i : Fin n) :
    adjacent G i i = false := by
  unfold adjacent
  simp

private lemma adjacent_symm {n : ℕ} (G : Sample n) (i j : Fin n) :
    adjacent G i j = adjacent G j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [adjacent_eq_sample_edgeOf G h, adjacent_eq_sample_edgeOf G (Ne.symm h), edgeOf_symm h]

private lemma edgeOf_inj_right {n : ℕ} {i j1 j2 : Fin n} (h1 : i ≠ j1) (h2 : i ≠ j2)
    (heq : edgeOf i j1 h1 = edgeOf i j2 h2) : j1 = j2 := by
  have h := congrArg (otherEndpoint i) heq
  simpa [otherEndpoint_edgeOf] using h

private def X {n : ℕ} (p : ℝ) (G : Sample n) (e : Edge n) : ℝ :=
  (if G e then (1 : ℝ) else 0) - p

private noncomputable def M {n : ℕ} (p : ℝ) (G : Sample n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if h : i = j then 0 else X p G (edgeOf i j h)

private lemma M_isHermitian {n : ℕ} (p : ℝ) (G : Sample n) : (M p G).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, M]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceDIte]
    rw [edgeOf_symm h']

private lemma E_prod_X {n m : ℕ} (p : ℝ) (f : Fin m → Edge n) :
    E n p (fun G => ∏ t : Fin m, X p G (f t)) =
      ∏ e ∈ Finset.image f Finset.univ,
        (p * (1 - p) ^ ((Finset.univ.filter (fun t => f t = e)).card) +
          (1 - p) * (-p) ^ ((Finset.univ.filter (fun t => f t = e)).card)) := by
  have hgroup : ∀ G : Sample n,
      ∏ t : Fin m, X p G (f t) =
        ∏ e ∈ Finset.image f Finset.univ,
          (X p G e) ^ ((Finset.univ.filter (fun t => f t = e)).card) := by
    intro G
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.image f Finset.univ)
      (fun t _ => Finset.mem_image_of_mem f (Finset.mem_univ t))]
    refine Finset.prod_congr rfl fun e _ => ?_
    calc ∏ t ∈ Finset.univ.filter (fun t => f t = e), X p G (f t)
        = ∏ t ∈ Finset.univ.filter (fun t => f t = e), X p G e := by
          refine Finset.prod_congr rfl fun t ht => ?_
          rw [(Finset.mem_filter.mp ht).2]
      _ = (X p G e) ^ ((Finset.univ.filter (fun t => f t = e)).card) := by
          rw [Finset.prod_const]
  simp_rw [hgroup]
  have hsub := E_prod_subset (n := n) p (Finset.image f Finset.univ)
    (fun e b => (((if b then (1 : ℝ) else 0) - p) ^
      ((Finset.univ.filter (fun t => f t = e)).card)))
  simpa [X] using hsub

private lemma E_prod_X_eq_zero_of_mult_one {n m : ℕ} (p : ℝ) (f : Fin m → Edge n)
    {e0 : Edge n} (he0 : e0 ∈ Finset.image f Finset.univ)
    (h1 : (Finset.univ.filter (fun t => f t = e0)).card = 1) :
    E n p (fun G => ∏ t : Fin m, X p G (f t)) = 0 := by
  rw [E_prod_X]
  refine Finset.prod_eq_zero he0 ?_
  rw [h1]
  ring

private lemma abs_single_edge_moment_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℕ} (hc : 2 ≤ c) :
    |p * (1 - p) ^ c + (1 - p) * (-p) ^ c| ≤ p := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hpow1 : (1 - p) ^ c ≤ (1 - p) ^ 2 :=
    pow_le_pow_of_le_one h1p0 h1p1 hc
  have hpow2 : p ^ c ≤ p ^ 2 :=
    pow_le_pow_of_le_one hp0 hp1 hc
  calc |p * (1 - p) ^ c + (1 - p) * (-p) ^ c|
      ≤ |p * (1 - p) ^ c| + |(1 - p) * (-p) ^ c| := abs_add_le _ _
    _ = p * (1 - p) ^ c + (1 - p) * p ^ c := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_pow, abs_of_nonneg h1p0,
          abs_pow, abs_neg, abs_of_nonneg hp0]
    _ ≤ p * (1 - p) ^ 2 + (1 - p) * p ^ 2 := by gcongr
    _ = p * (1 - p) := by ring
    _ ≤ p * 1 := by gcongr
    _ = p := mul_one p

private lemma abs_E_prod_X_le {n m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Fin m → Edge n)
    (h2 : ∀ e ∈ Finset.image f Finset.univ, 2 ≤ (Finset.univ.filter (fun t => f t = e)).card) :
    |E n p (fun G => ∏ t : Fin m, X p G (f t))| ≤ p ^ (Finset.image f Finset.univ).card := by
  rw [E_prod_X, Finset.abs_prod]
  calc ∏ e ∈ Finset.image f Finset.univ,
          |p * (1 - p) ^ ((Finset.univ.filter (fun t => f t = e)).card) +
            (1 - p) * (-p) ^ ((Finset.univ.filter (fun t => f t = e)).card)|
      ≤ ∏ _e ∈ Finset.image f Finset.univ, p := by
        refine Finset.prod_le_prod (fun e _ => abs_nonneg _) fun e he => ?_
        exact abs_single_edge_moment_le hp0 hp1 (h2 e he)
    _ = p ^ (Finset.image f Finset.univ).card := Finset.prod_const _

private lemma card_image_mul_two_le {α : Type*} [DecidableEq α] {m : ℕ} (f : Fin m → α)
    (h2 : ∀ x ∈ Finset.image f Finset.univ, 2 ≤ (Finset.univ.filter (fun t => f t = x)).card) :
    2 * (Finset.image f Finset.univ).card ≤ m := by
  have hsum : ∑ x ∈ Finset.image f Finset.univ,
      (Finset.univ.filter (fun t => f t = x)).card = m := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := Finset.image f Finset.univ) (f := f)
      (fun t _ => Finset.mem_image_of_mem f (Finset.mem_univ t))
    simpa [Fintype.card_fin] using h.symm
  calc 2 * (Finset.image f Finset.univ).card
      = ∑ _x ∈ Finset.image f Finset.univ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ Finset.image f Finset.univ, (Finset.univ.filter (fun t => f t = x)).card :=
        Finset.sum_le_sum fun x hx => h2 x hx
    _ = m := hsum

/-! ### Part 3: Combinatorial tuple counting and sum-of-powers identity -/

private lemma sum_pow_eq_sum_pi {α : Type*} [Fintype α] (f : α → ℝ) (m : ℕ) :
    (∑ x : α, f x) ^ m = ∑ v : Fin m → α, ∏ t : Fin m, f (v t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last m))
        left_inv := fun ⟨v, x⟩ => by
          ext t
          · simp [Fin.init, Fin.snoc]
          · simp [Fin.snoc]
        right_inv := fun v => by
          ext t
          refine Fin.lastCases ?_ (fun i => ?_) t
          · simp [Fin.snoc]
          · simp [Fin.init, Fin.snoc] }
    refine Fintype.sum_equiv e _ _ fun ⟨v, x⟩ => ?_
    rw [Fin.prod_univ_castSucc]
    simp [e, Fin.snoc]

private lemma choose_le_pow (n c : ℕ) : n.choose c ≤ n ^ c := by
  have h2 : n.descFactorial c ≤ n ^ c := Nat.descFactorial_le_pow n c
  have hfac : 1 ≤ c.factorial := Nat.factorial_pos c
  calc n.choose c = n.choose c * 1 := (mul_one _).symm
    _ ≤ n.choose c * c.factorial := Nat.mul_le_mul_left _ hfac
    _ = n.descFactorial c := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ c := h2

private lemma card_tuples_image_card_eq_le (n m c : ℕ) :
    (Finset.univ.filter (fun v : Fin m → Fin n =>
      (Finset.image v Finset.univ).card = c)).card ≤ n ^ c * c ^ m := by
  have hsub : Finset.univ.filter (fun v : Fin m → Fin n =>
        (Finset.image v Finset.univ).card = c) ⊆
      (Finset.powersetCard c (Finset.univ : Finset (Fin n))).biUnion
        (fun S => Fintype.piFinset (fun _ : Fin m => S)) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_biUnion]
    refine ⟨Finset.image v Finset.univ, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hv.2⟩
    · rw [Fintype.mem_piFinset]
      intro t
      exact Finset.mem_image_of_mem v (Finset.mem_univ t)
  calc (Finset.univ.filter (fun v : Fin m → Fin n =>
          (Finset.image v Finset.univ).card = c)).card
      ≤ ((Finset.powersetCard c (Finset.univ : Finset (Fin n))).biUnion
          (fun S => Fintype.piFinset (fun _ : Fin m => S))).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ Finset.powersetCard c (Finset.univ : Finset (Fin n)),
          (Fintype.piFinset (fun _ : Fin m => S)).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ Finset.powersetCard c (Finset.univ : Finset (Fin n)), c ^ m := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hS).2]
    _ = (Finset.powersetCard c (Finset.univ : Finset (Fin n))).card * c ^ m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = n.choose c * c ^ m := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ n ^ c * c ^ m := Nat.mul_le_mul_right _ (choose_le_pow n c)

/-! ### Part 4: Degree concentration via 2s-th moment -/

private lemma degree_sub_exp_eq_sum_M {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (G : Sample n) (i : Fin n) :
    (degree G i : ℝ) - ((n : ℝ) - 1) * p = ∑ j : Fin n, M p G i j := by
  have hdeg : (degree G i : ℝ) = ∑ j : Fin n, (if adjacent G i j then (1 : ℝ) else 0) := by
    unfold degree
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases adjacent G i j <;> simp
  have hsum_p : ((n : ℝ) - 1) * p = ∑ j : Fin n, (if i = j then (0 : ℝ) else p) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin n => ¬ i = j)).card = n - 1 := by
      have : Finset.univ.filter (fun j : Fin n => ¬ i = j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_sub hn, Nat.cast_one]
  rw [hdeg, hsum_p, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold M X
  by_cases h : i = j
  · subst h; simp [adjacent_self]
  · simp [h, adjacent_eq_sample_edgeOf G h]

private lemma E_deg_sub_pow_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hnp : 1 ≤ (n : ℝ) * p) (s : ℕ) (i : Fin n) :
    E n p (fun G => ((degree G i : ℝ) - ((n : ℝ) - 1) * p) ^ (2 * s)) ≤
      ((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * s)) * ((n : ℝ) * p) ^ s := by
  simp_rw [degree_sub_exp_eq_sum_M hn p _ i, sum_pow_eq_sum_pi]
  rw [E_sum]
  have hterm : ∀ v : Fin (2 * s) → Fin n,
      E n p (fun G => ∏ t : Fin (2 * s), M p G i (v t)) ≤
        if (Finset.image v Finset.univ).card ≤ s then
          p ^ (Finset.image v Finset.univ).card
        else 0 := by
    intro v
    by_cases hhit : ∃ t : Fin (2 * s), i = v t
    · obtain ⟨t0, ht0⟩ := hhit
      have hzero : ∀ G : Sample n, ∏ t : Fin (2 * s), M p G i (v t) = 0 := fun G =>
        Finset.prod_eq_zero (Finset.mem_univ t0) (by simp [M, ht0])
      simp_rw [hzero]
      rw [E_const]
      split_ifs
      · exact pow_nonneg hp0 _
      · rfl
    · push Not at hhit
      let f : Fin (2 * s) → Edge n := fun t => edgeOf i (v t) (hhit t)
      have hf_eq : ∀ G : Sample n,
          ∏ t : Fin (2 * s), M p G i (v t) = ∏ t : Fin (2 * s), X p G (f t) := by
        intro G
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [M, f, hhit t]
      simp_rw [hf_eq]
      have hcard_eq : (Finset.image f Finset.univ).card = (Finset.image v Finset.univ).card := by
        have himg : Finset.image (otherEndpoint i) (Finset.image f Finset.univ) =
            Finset.image v Finset.univ := by
          rw [Finset.image_image]
          refine Finset.image_congr fun t _ => ?_
          exact otherEndpoint_edgeOf (hhit t)
        rw [← himg]
        symm
        refine Finset.card_image_of_injOn fun e1 he1 e2 he2 heq => ?_
        rcases Finset.mem_image.mp he1 with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨t2, _, rfl⟩
        have hv : v t1 = v t2 := by
          simpa [f, otherEndpoint_edgeOf] using heq
        simp [f, hv]
      by_cases h2 : ∀ e ∈ Finset.image f Finset.univ,
          2 ≤ (Finset.univ.filter (fun t => f t = e)).card
      · have hle_s : (Finset.image v Finset.univ).card ≤ s := by
          have hmul := card_image_mul_two_le f h2
          omega
        rw [if_pos hle_s, ← hcard_eq]
        exact (le_abs_self _).trans (abs_E_prod_X_le hp0 hp1 f h2)
      · push Not at h2
        obtain ⟨e0, he0, hlt2⟩ := h2
        have hpos : 0 < (Finset.univ.filter (fun t => f t = e0)).card := by
          rcases Finset.mem_image.mp he0 with ⟨t0, _, rfl⟩
          exact Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have h1 : (Finset.univ.filter (fun t => f t = e0)).card = 1 := by omega
        rw [E_prod_X_eq_zero_of_mult_one p f he0 h1]
        split_ifs
        · exact pow_nonneg hp0 _
        · rfl
  calc ∑ v : Fin (2 * s) → Fin n, E n p (fun G => ∏ t : Fin (2 * s), M p G i (v t))
      ≤ ∑ v : Fin (2 * s) → Fin n,
          (if (Finset.image v Finset.univ).card ≤ s then
            p ^ (Finset.image v Finset.univ).card
          else 0) := Finset.sum_le_sum fun v _ => hterm v
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
            (Finset.image v Finset.univ).card ≤ s),
          p ^ (Finset.image v Finset.univ).card := by
        rw [Finset.sum_filter]
    _ = ∑ c ∈ Finset.range (s + 1),
          ∑ v ∈ (Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
            (Finset.image v Finset.univ).card ≤ s)).filter
              (fun v => (Finset.image v Finset.univ).card = c),
            p ^ (Finset.image v Finset.univ).card := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun v hv => ?_) _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ c ∈ Finset.range (s + 1),
          ((s : ℝ) ^ (2 * s)) * ((n : ℝ) * p) ^ s := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hcs : c ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        have hfilt : (Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
            (Finset.image v Finset.univ).card ≤ s)).filter
              (fun v => (Finset.image v Finset.univ).card = c) =
            Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
              (Finset.image v Finset.univ).card = c) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hcs, h⟩⟩
        rw [hfilt]
        have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
              (Finset.image v Finset.univ).card = c),
            p ^ (Finset.image v Finset.univ).card =
            ((Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
              (Finset.image v Finset.univ).card = c)).card : ℝ) * p ^ c := by
          trans ∑ _v ∈ Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
              (Finset.image v Finset.univ).card = c), p ^ c
          · refine Finset.sum_congr rfl fun v hv => ?_
            rw [(Finset.mem_filter.mp hv).2]
          · rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcard_le : ((Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
              (Finset.image v Finset.univ).card = c)).card : ℝ) ≤ (n : ℝ) ^ c * (c : ℝ) ^ (2 * s) := by
          exact_mod_cast card_tuples_image_card_eq_le n (2 * s) c
        calc ((Finset.univ.filter (fun v : Fin (2 * s) → Fin n =>
                (Finset.image v Finset.univ).card = c)).card : ℝ) * p ^ c
            ≤ ((n : ℝ) ^ c * (c : ℝ) ^ (2 * s)) * p ^ c := by
              gcongr
          _ = (c : ℝ) ^ (2 * s) * ((n : ℝ) * p) ^ c := by
              rw [mul_pow]; ring
          _ ≤ (s : ℝ) ^ (2 * s) * ((n : ℝ) * p) ^ s := by
              have hcs' : (c : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcs
              gcongr
    _ = ((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * s)) * ((n : ℝ) * p) ^ s := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma prob_bad_deg_le {n : ℕ} (hn : 1 ≤ n) {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hnp : 1 ≤ (n : ℝ) * p) (ht : 0 < t) (s : ℕ) :
    probability n p (fun G => ∃ i : Fin n, t ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p|) ≤
      (n : ℝ) * (((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * s)) * ((n : ℝ) * p) ^ s) / t ^ (2 * s) := by
  calc probability n p (fun G => ∃ i : Fin n, t ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p|)
      ≤ ∑ i : Fin n, probability n p (fun G => t ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p|) :=
        prob_exists_le_sum hp0 hp1 _
    _ ≤ ∑ _i : Fin n,
          (((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * s)) * ((n : ℝ) * p) ^ s) / t ^ (2 * s) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmono : probability n p (fun G => t ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p|) ≤
            probability n p (fun G => t ^ (2 * s) ≤ ((degree G i : ℝ) - ((n : ℝ) - 1) * p) ^ (2 * s)) := by
          refine prob_mono hp0 hp1 fun G hG => ?_
          have hpow : t ^ (2 * s) ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p| ^ (2 * s) :=
            pow_le_pow_left₀ ht.le hG (2 * s)
          rwa [Even.pow_abs (even_two_mul s)] at hpow
        have hmark := markov (n := n) hp0 hp1 (pow_pos ht (2 * s))
          (f := fun G => ((degree G i : ℝ) - ((n : ℝ) - 1) * p) ^ (2 * s))
          (fun G => Even.pow_nonneg (even_two_mul s) _)
        exact hmono.trans (hmark.trans (div_le_div_of_nonneg_right
          (E_deg_sub_pow_le hn hp0 hp1 hnp s i) (pow_nonneg ht.le _)))
    _ = (n : ℝ) * (((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * s)) * ((n : ℝ) * p) ^ s) / t ^ (2 * s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Part 5: Trace moment bound on `M p G` -/

private def nextIdx {m : ℕ} (hm : 0 < m) (t : Fin m) : Fin m :=
  ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩

private lemma matrix_pow_apply_sum_walks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    (i j : Fin n) :
    (A ^ m) i j =
      ∑ v : {v : Fin (m + 1) → Fin n // v 0 = i ∧ v (Fin.last m) = j},
        ∏ t : Fin m, A (v.1 t.castSucc) (v.1 t.succ) := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij
      have hcard : Fintype.card {v : Fin 1 → Fin n // v 0 = i ∧ v (Fin.last 0) = i} = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => i, rfl, rfl⟩, ?_⟩
        intro ⟨v, hv0, _⟩
        apply Subtype.ext
        funext t
        change v t = i
        rw [Fin.eq_zero t, hv0]
      rw [if_pos rfl, hcard]
      norm_num
    · have hemp : IsEmpty {v : Fin 1 → Fin n // v 0 = i ∧ v (Fin.last 0) = j} :=
        ⟨fun ⟨v, hv0, hvl⟩ => hij (hv0.symm.trans hvl)⟩
      rw [if_neg hij, Fintype.card_eq_zero]
      norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    rw [← Fintype.sum_sigma']
    let e : (k : Fin n) × {v : Fin (m + 1) → Fin n // v 0 = i ∧ v (Fin.last m) = k} ≃
        {w : Fin (m + 2) → Fin n // w 0 = i ∧ w (Fin.last (m + 1)) = j} :=
      { toFun := fun ⟨k, ⟨v, hv0, hvl⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => Fin n) v j,
            by
              rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
              exact hv0,
            by exact Fin.snoc_last (α := fun _ => Fin n) j v⟩
        invFun := fun ⟨w, hw0, hwl⟩ =>
          ⟨w (Fin.last m).castSucc,
            ⟨Fin.init w,
              by simpa [Fin.init] using hw0,
              by simp [Fin.init]⟩⟩
        left_inv := by
          rintro ⟨k, ⟨v, hv0, rfl⟩⟩
          have h1 : ∀ (a b : Fin n) (p q : Fin (m + 1) → Fin n)
              (hp : p 0 = i ∧ p (Fin.last m) = a) (hq : q 0 = i ∧ q (Fin.last m) = b),
              a = b → p = q →
              (⟨a, ⟨p, hp⟩⟩ : (k : Fin n) × {v : Fin (m + 1) → Fin n // v 0 = i ∧ v (Fin.last m) = k}) =
                ⟨b, ⟨q, hq⟩⟩ := by
            rintro a _ p _ hp hq rfl rfl
            rfl
          refine h1 _ _ _ _ _ _ (Fin.snoc_castSucc (α := fun _ => Fin n) j v (Fin.last m)) ?_
          funext t
          exact Fin.snoc_castSucc (α := fun _ => Fin n) j v t
        right_inv := fun ⟨w, hw0, hwl⟩ => by
          apply Subtype.ext
          funext t
          change Fin.snoc (α := fun _ => Fin n) (Fin.init w) j t = w t
          refine Fin.lastCases ?_ (fun a => ?_) t
          · rw [Fin.snoc_last, hwl]
          · rw [Fin.snoc_castSucc]; rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨k, ⟨v, hv0, hvl⟩⟩ => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ => ?_
      have h1 : Fin.snoc (α := fun _ => Fin n) v j t.castSucc.castSucc = v t.castSucc :=
        Fin.snoc_castSucc (α := fun _ => Fin n) j v t.castSucc
      have h2 : Fin.snoc (α := fun _ => Fin n) v j t.castSucc.succ = v t.succ := by
        have : t.castSucc.succ = t.succ.castSucc := rfl
        rw [this, Fin.snoc_castSucc]
      simp [e, h1, h2]
    · have h1 : Fin.snoc (α := fun _ => Fin n) v j (Fin.last m).castSucc = k := by
        rw [Fin.snoc_castSucc, hvl]
      simp [e, h1]

private lemma trace_pow_eq_sum_closed_walks {n m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (A ^ m) =
      ∑ v : Fin m → Fin n, ∏ t : Fin m, A (v t) (v (nextIdx hm t)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [matrix_pow_apply_sum_walks]
  rw [← Fintype.sum_sigma']
  let e : (i : Fin n) × {w : Fin (m + 1) → Fin n // w 0 = i ∧ w (Fin.last m) = i} ≃
      (Fin m → Fin n) :=
    { toFun := fun ⟨_, ⟨w, _, _⟩⟩ t => w t.castSucc
      invFun := fun v =>
        ⟨v ⟨0, hm⟩,
          ⟨Fin.snoc (α := fun _ => Fin n) v (v ⟨0, hm⟩),
            by
              have h0 : (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc := by ext; rfl
              rw [h0, Fin.snoc_castSucc],
            by exact Fin.snoc_last _ _⟩⟩
      left_inv := by
        rintro ⟨i, ⟨w, rfl, hwl⟩⟩
        have hw : Fin.snoc (α := fun _ => Fin n) (fun t : Fin m => w t.castSucc)
            (w (⟨0, hm⟩ : Fin m).castSucc) = w := by
          funext t
          refine Fin.lastCases ?_ (fun a => ?_) t
          · rw [Fin.snoc_last, hwl]; rfl
          · rw [Fin.snoc_castSucc]
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext hw))
      right_inv := fun v => by
        funext t
        exact Fin.snoc_castSucc _ _ t }
  refine Fintype.sum_equiv e _ _ fun ⟨i, ⟨w, hw0, hwl⟩⟩ => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  change A (w t.castSucc) (w t.succ) = A (w t.castSucc) (w (nextIdx hm t).castSucc)
  congr 1
  by_cases hlt : t.1 + 1 < m
  · have hnext : nextIdx hm t = ⟨t.1 + 1, hlt⟩ := by
      ext; exact Nat.mod_eq_of_lt hlt
    rw [hnext]
    congr 1
  · have heq : t.1 + 1 = m := by omega
    have hnext : nextIdx hm t = ⟨0, hm⟩ := by
      ext; simp [nextIdx, heq]
    have hsucc : t.succ = Fin.last m := by
      ext; exact heq
    have h0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := by ext; rfl
    rw [hnext, hsucc, h0, hw0, hwl]

private lemma walk_vertices_le_edges_add_one {n m : ℕ} (hm : 2 ≤ m)
    (v : Fin m → Fin n) (hne : ∀ t : Fin m, v t ≠ v (nextIdx (by omega) t)) :
    (Finset.image v Finset.univ).card ≤
      (Finset.image (fun t : Fin m => edgeOf (v t) (v (nextIdx (by omega) t)) (hne t))
        Finset.univ).card + 1 := by
  have hm0 : 0 < m := by omega
  let f : Fin m → Edge n := fun t => edgeOf (v t) (v (nextIdx hm0 t)) (hne t)
  let V : ℕ → Finset (Fin n) := fun q => (Finset.univ.filter (fun t : Fin m => t.1 < q)).image v
  let Eset : ℕ → Finset (Edge n) := fun q =>
    (Finset.univ.filter (fun t : Fin m => t.1 + 1 < q)).image f
  have hrec : ∀ q : ℕ, 1 ≤ q → q ≤ m →
      (V q).card ≤ (Eset q).card + 1 ∧ ∀ e ∈ Eset q, e.1.1 ∈ V q ∧ e.1.2 ∈ V q := by
    intro q hq1 hqm
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0
        have hV1 : V 1 = {v ⟨0, hm0⟩} := by
          ext x
          simp only [V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have ht0 : t = ⟨0, hm0⟩ := Fin.ext (by dsimp; omega)
            rw [ht0]
          · rintro rfl
            exact ⟨⟨0, hm0⟩, by dsimp; omega, rfl⟩
        have hE1 : Eset 1 = ∅ := by
          ext e
          simp only [Eset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_exists]
          intro t ht
          omega
        rw [hV1, hE1]
        simp
      · have hq1' : 1 ≤ q := by omega
        have hqm' : q ≤ m := by omega
        obtain ⟨hcard_ih, hend_ih⟩ := ih hq1' hqm'
        have hlt_q : q < m := by omega
        have hlt_qm1 : q - 1 < m := by omega
        let tq : Fin m := ⟨q, hlt_q⟩
        let tqm1 : Fin m := ⟨q - 1, hlt_qm1⟩
        have hnext_qm1 : nextIdx hm0 tqm1 = tq := by
          ext
          simp only [nextIdx, tqm1, tq]
          have h1 : q - 1 + 1 = q := by omega
          rw [h1, Nat.mod_eq_of_lt hlt_q]
        have hVsucc : V (q + 1) = insert (v tq) (V q) := by
          ext x
          simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases hteq : t.1 = q
            · left
              have : t = tq := by ext; exact hteq
              rw [this]
            · right
              exact ⟨t, by omega, rfl⟩
          · rintro (rfl | ⟨t, ht, rfl⟩)
            · exact ⟨tq, by simp [tq], rfl⟩
            · exact ⟨t, by omega, rfl⟩
        have hEsucc : Eset (q + 1) = insert (f tqm1) (Eset q) := by
          ext e
          simp only [Eset, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases hteq : t.1 = q - 1
            · left
              have : t = tqm1 := by ext; exact hteq
              rw [this]
            · right
              exact ⟨t, by omega, rfl⟩
          · rintro (rfl | ⟨t, ht, rfl⟩)
            · exact ⟨tqm1, by simp [tqm1]; omega, rfl⟩
            · exact ⟨t, by omega, rfl⟩
        have htqm1_mem : v tqm1 ∈ V q := by
          simp only [V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨tqm1, by simp [tqm1]; omega, rfl⟩
        have hftqm1_ends : (f tqm1).1.1 ∈ V (q + 1) ∧ (f tqm1).1.2 ∈ V (q + 1) := by
          have hvn : v (nextIdx hm0 tqm1) = v tq := congrArg v hnext_qm1
          have hends := edgeOf_endpoints (hne tqm1)
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h2' : (f tqm1).1.2 = v tq := h2.trans hvn
            rw [hVsucc]
            exact ⟨Finset.mem_insert_of_mem (h1.symm ▸ htqm1_mem),
              h2'.symm ▸ Finset.mem_insert_self _ _⟩
          · have h1' : (f tqm1).1.1 = v tq := h1.trans hvn
            rw [hVsucc]
            exact ⟨h1'.symm ▸ Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (h2.symm ▸ htqm1_mem)⟩
        refine ⟨?_, ?_⟩
        · rw [hVsucc, hEsucc]
          by_cases hmem : v tq ∈ V q
          · rw [Finset.insert_eq_of_mem hmem]
            exact hcard_ih.trans (Nat.add_le_add_right (Finset.card_le_card (Finset.subset_insert _ _)) 1)
          · have hf_not_mem : f tqm1 ∉ Eset q := by
              intro hcontra
              obtain ⟨he1, he2⟩ := hend_ih (f tqm1) hcontra
              have hvn : v (nextIdx hm0 tqm1) = v tq := congrArg v hnext_qm1
              have hends := edgeOf_endpoints (hne tqm1)
              rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
              · have h2' : (f tqm1).1.2 = v tq := h2.trans hvn
                exact hmem (h2' ▸ he2)
              · have h1' : (f tqm1).1.1 = v tq := h1.trans hvn
                exact hmem (h1' ▸ he1)
            rw [Finset.card_insert_of_notMem hmem, Finset.card_insert_of_notMem hf_not_mem]
            omega
        · intro e he
          rw [hEsucc, Finset.mem_insert] at he
          rcases he with rfl | heq
          · exact hftqm1_ends
          · obtain ⟨h1, h2⟩ := hend_ih e heq
            rw [hVsucc]
            exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩
  have hVm : V m = Finset.image v Finset.univ := by
    ext x
    simp [V]
  have hEm_sub : Eset m ⊆ Finset.image f Finset.univ := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    exact Finset.mem_image_of_mem f (Finset.mem_univ t)
  have hfinal := (hrec m (by omega) le_rfl).1
  rw [hVm] at hfinal
  exact hfinal.trans (Nat.add_le_add_right (Finset.card_le_card hEm_sub) 1)

private lemma E_trace_M_pow_le {n r : ℕ} (hr : 1 ≤ r) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hnp : 1 ≤ (n : ℝ) * p) :
    E n p (fun G => Matrix.trace ((M p G) ^ (2 * r))) ≤
      ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ (2 * r)) * (n : ℝ) * ((n : ℝ) * p) ^ r := by
  have hm0 : 0 < 2 * r := by omega
  have hm2 : 2 ≤ 2 * r := by omega
  simp_rw [trace_pow_eq_sum_closed_walks hm0]
  rw [E_sum]
  have hterm : ∀ v : Fin (2 * r) → Fin n,
      E n p (fun G => ∏ t : Fin (2 * r), M p G (v t) (v (nextIdx hm0 t))) ≤
        if 2 ≤ (Finset.image v Finset.univ).card ∧ (Finset.image v Finset.univ).card ≤ r + 1 then
          p ^ ((Finset.image v Finset.univ).card - 1)
        else 0 := by
    intro v
    by_cases hhit : ∃ t : Fin (2 * r), v t = v (nextIdx hm0 t)
    · obtain ⟨t0, ht0⟩ := hhit
      have hzero : ∀ G : Sample n,
          ∏ t : Fin (2 * r), M p G (v t) (v (nextIdx hm0 t)) = 0 := fun G =>
        Finset.prod_eq_zero (Finset.mem_univ t0) (by simp [M, ht0])
      simp_rw [hzero]
      rw [E_const]
      split_ifs
      · exact pow_nonneg hp0 _
      · rfl
    · push Not at hhit
      let f : Fin (2 * r) → Edge n := fun t => edgeOf (v t) (v (nextIdx hm0 t)) (hhit t)
      have hf_eq : ∀ G : Sample n,
          ∏ t : Fin (2 * r), M p G (v t) (v (nextIdx hm0 t)) =
            ∏ t : Fin (2 * r), X p G (f t) := by
        intro G
        refine Finset.prod_congr rfl fun t _ => ?_
        simp [M, f, hhit t]
      simp_rw [hf_eq]
      by_cases h2 : ∀ e ∈ Finset.image f Finset.univ,
          2 ≤ (Finset.univ.filter (fun t => f t = e)).card
      · have hE_le : (Finset.image f Finset.univ).card ≤ r := by
          have hmul := card_image_mul_two_le f h2
          omega
        have hV_le : (Finset.image v Finset.univ).card ≤ (Finset.image f Finset.univ).card + 1 :=
          walk_vertices_le_edges_add_one hm2 v hhit
        have hV_ge2 : 2 ≤ (Finset.image v Finset.univ).card := by
          have hne0 : v ⟨0, hm0⟩ ≠ v (nextIdx hm0 ⟨0, hm0⟩) := hhit ⟨0, hm0⟩
          have hpair : ({v ⟨0, hm0⟩, v (nextIdx hm0 ⟨0, hm0⟩)} : Finset (Fin n)) ⊆
              Finset.image v Finset.univ := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image_of_mem v (Finset.mem_univ _)
            · exact Finset.mem_image_of_mem v (Finset.mem_univ _)
          calc 2 = ({v ⟨0, hm0⟩, v (nextIdx hm0 ⟨0, hm0⟩)} : Finset (Fin n)).card :=
                (Finset.card_pair hne0).symm
            _ ≤ (Finset.image v Finset.univ).card := Finset.card_le_card hpair
        have hcond : 2 ≤ (Finset.image v Finset.univ).card ∧
            (Finset.image v Finset.univ).card ≤ r + 1 := ⟨hV_ge2, by omega⟩
        rw [if_pos hcond]
        calc E n p (fun G => ∏ t : Fin (2 * r), X p G (f t))
            ≤ |E n p (fun G => ∏ t : Fin (2 * r), X p G (f t))| := le_abs_self _
          _ ≤ p ^ (Finset.image f Finset.univ).card := abs_E_prod_X_le hp0 hp1 f h2
          _ ≤ p ^ ((Finset.image v Finset.univ).card - 1) :=
              pow_le_pow_of_le_one hp0 hp1 (by omega)
      · push Not at h2
        obtain ⟨e0, he0, hlt2⟩ := h2
        have hpos : 0 < (Finset.univ.filter (fun t => f t = e0)).card := by
          rcases Finset.mem_image.mp he0 with ⟨t0, _, rfl⟩
          exact Finset.card_pos.mpr ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have h1 : (Finset.univ.filter (fun t => f t = e0)).card = 1 := by omega
        rw [E_prod_X_eq_zero_of_mult_one p f he0 h1]
        split_ifs
        · exact pow_nonneg hp0 _
        · rfl
  calc ∑ v : Fin (2 * r) → Fin n,
          E n p (fun G => ∏ t : Fin (2 * r), M p G (v t) (v (nextIdx hm0 t)))
      ≤ ∑ v : Fin (2 * r) → Fin n,
          (if 2 ≤ (Finset.image v Finset.univ).card ∧ (Finset.image v Finset.univ).card ≤ r + 1 then
            p ^ ((Finset.image v Finset.univ).card - 1)
          else 0) := Finset.sum_le_sum fun v _ => hterm v
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
            2 ≤ (Finset.image v Finset.univ).card ∧ (Finset.image v Finset.univ).card ≤ r + 1),
          p ^ ((Finset.image v Finset.univ).card - 1) := by
        rw [Finset.sum_filter]
    _ = ∑ c ∈ Finset.range (r + 2),
          ∑ v ∈ (Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
            2 ≤ (Finset.image v Finset.univ).card ∧ (Finset.image v Finset.univ).card ≤ r + 1)).filter
              (fun v => (Finset.image v Finset.univ).card = c),
            p ^ ((Finset.image v Finset.univ).card - 1) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun v hv => ?_) _
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hv).2.2; omega)
    _ ≤ ∑ c ∈ Finset.range (r + 2),
          (((r + 1 : ℕ) : ℝ) ^ (2 * r)) * (n : ℝ) * ((n : ℝ) * p) ^ r := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hcr : c ≤ r + 1 := by have := Finset.mem_range.mp hc; omega
        by_cases hc2 : 2 ≤ c
        · have hfilt : (Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
              2 ≤ (Finset.image v Finset.univ).card ∧ (Finset.image v Finset.univ).card ≤ r + 1)).filter
                (fun v => (Finset.image v Finset.univ).card = c) =
              Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
                (Finset.image v Finset.univ).card = c) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨⟨h.symm ▸ hc2, h.symm ▸ hcr⟩, h⟩⟩
          rw [hfilt]
          have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
                (Finset.image v Finset.univ).card = c),
              p ^ ((Finset.image v Finset.univ).card - 1) =
              ((Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
                (Finset.image v Finset.univ).card = c)).card : ℝ) * p ^ (c - 1) := by
            trans ∑ _v ∈ Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
                (Finset.image v Finset.univ).card = c), p ^ (c - 1)
            · refine Finset.sum_congr rfl fun v hv => ?_
              rw [(Finset.mem_filter.mp hv).2]
            · rw [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq]
          have hcard_le : ((Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
                (Finset.image v Finset.univ).card = c)).card : ℝ) ≤
              (n : ℝ) ^ c * (c : ℝ) ^ (2 * r) := by
            exact_mod_cast card_tuples_image_card_eq_le n (2 * r) c
          have hpow_n : (n : ℝ) ^ c = (n : ℝ) * (n : ℝ) ^ (c - 1) := by
            conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ, mul_comm]
          calc ((Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
                  (Finset.image v Finset.univ).card = c)).card : ℝ) * p ^ (c - 1)
              ≤ ((n : ℝ) ^ c * (c : ℝ) ^ (2 * r)) * p ^ (c - 1) := by gcongr
            _ = (c : ℝ) ^ (2 * r) * (n : ℝ) * ((n : ℝ) * p) ^ (c - 1) := by
                rw [hpow_n, mul_pow]; ring
            _ ≤ ((r + 1 : ℕ) : ℝ) ^ (2 * r) * (n : ℝ) * ((n : ℝ) * p) ^ r := by
                have hcr' : (c : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hcr
                have hnp_pow : ((n : ℝ) * p) ^ (c - 1) ≤ ((n : ℝ) * p) ^ r :=
                  pow_le_pow_right₀ hnp (by omega)
                gcongr
        · have hemp : (Finset.univ.filter (fun v : Fin (2 * r) → Fin n =>
              2 ≤ (Finset.image v Finset.univ).card ∧ (Finset.image v Finset.univ).card ≤ r + 1)).filter
                (fun v => (Finset.image v Finset.univ).card = c) = ∅ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro h1 h2
            omega
          rw [hemp, Finset.sum_empty]
          positivity
    _ = ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ (2 * r)) * (n : ℝ) * ((n : ℝ) * p) ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### Part 6: Spectral theory helpers for real symmetric matrices -/

private lemma hermitian_pow_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ m) * Uᵀ := by
  intro U m
  have hU_mul_Ut : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul_U : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hbase : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using h
  induction m with
  | zero =>
    simp [Matrix.diagonal_one, hU_mul_Ut]
  | succ m ih =>
    conv_lhs => rw [pow_succ, ih]
    conv_lhs => arg 2; rw [hbase]
    calc (U * Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * Uᵀ) *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ)
        = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * (Uᵀ * U) *
            Matrix.diagonal hA.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ m) *
            Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          rw [hUt_mul_U, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ (m + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]

private lemma hermitian_trace_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (m : ℕ) :
    Matrix.trace (A ^ m) = ∑ i : Fin n, (hA.eigenvalues i) ^ m := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUt_mul_U : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [hermitian_pow_spectral hA m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUt_mul_U,
    Matrix.one_mul, Matrix.trace_diagonal]

private lemma hermitian_trace_even_pow_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (r : ℕ) :
    0 ≤ Matrix.trace (A ^ (2 * r)) := by
  rw [hermitian_trace_pow hA (2 * r)]
  exact Finset.sum_nonneg fun i _ => Even.pow_nonneg (even_two_mul r) _

private lemma hermitian_quad_eq_sum_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x : Fin n → ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    let y : Fin n → ℝ := Uᵀ *ᵥ x
    y ⬝ᵥ y = x ⬝ᵥ x ∧
      x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin n, hA.eigenvalues i * (y i) ^ 2 ∧
      ∀ k : ℕ, (A ^ k *ᵥ x) ⬝ᵥ (A ^ k *ᵥ x) =
        ∑ i : Fin n, (hA.eigenvalues i) ^ (2 * k) * (y i) ^ 2 := by
  intro U y
  have hU_mul_Ut : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUt_mul_U : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
    calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := rfl
      _ = ((Uᵀ *ᵥ x) ᵥ* Uᵀ) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (U *ᵥ (Uᵀ *ᵥ x)) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
      _ = ((U * Uᵀ) *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by rw [hU_mul_Ut, Matrix.one_mulVec]
  have hA1 : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [pow_one] using hermitian_pow_spectral hA 1
  have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin n, hA.eigenvalues i * (y i) ^ 2 := by
    calc x ⬝ᵥ (A *ᵥ x)
        = x ⬝ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ x) := by
            conv_lhs => rw [hA1]
      _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y)) := by
          simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : Fin n, hA.eigenvalues i * (y i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  refine ⟨hy_norm, hquad, fun k => ?_⟩
  have hAk := hermitian_pow_spectral hA k
  set z : Fin n → ℝ := Matrix.diagonal (fun i => (hA.eigenvalues i) ^ k) *ᵥ y
  have hAk_vec : A ^ k *ᵥ x = U *ᵥ z := by
    rw [hAk]
    simp only [U, z, y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  calc (A ^ k *ᵥ x) ⬝ᵥ (A ^ k *ᵥ x)
      = (U *ᵥ z) ⬝ᵥ (U *ᵥ z) := by rw [hAk_vec]
    _ = ((U *ᵥ z) ᵥ* U) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec]
    _ = (Uᵀ *ᵥ (U *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
    _ = ((Uᵀ * U) *ᵥ z) ⬝ᵥ z := by rw [Matrix.mulVec_mulVec]
    _ = z ⬝ᵥ z := by rw [hUt_mul_U, Matrix.one_mulVec]
    _ = ∑ i : Fin n, (hA.eigenvalues i) ^ (2 * k) * (y i) ^ 2 := by
        simp only [z, dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_mul]
        ring

private lemma quad_bound_of_trace_pow {n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (htr : Matrix.trace (A ^ (2 * r)) ≤ Λ ^ (2 * r)) :
    ∀ x : Fin n → ℝ, |x ⬝ᵥ (A *ᵥ x)| ≤ Λ * (x ⬝ᵥ x) := by
  have heig : ∀ i : Fin n, |hA.eigenvalues i| ≤ Λ := by
    intro i
    have hpow : |hA.eigenvalues i| ^ (2 * r) ≤ Λ ^ (2 * r) := by
      calc |hA.eigenvalues i| ^ (2 * r)
          = (hA.eigenvalues i) ^ (2 * r) := Even.pow_abs (even_two_mul r) _
        _ ≤ ∑ j : Fin n, (hA.eigenvalues j) ^ (2 * r) :=
            Finset.single_le_sum (fun j _ => Even.pow_nonneg (even_two_mul r) _) (Finset.mem_univ i)
        _ = Matrix.trace (A ^ (2 * r)) := (hermitian_trace_pow hA (2 * r)).symm
        _ ≤ Λ ^ (2 * r) := htr
    exact le_of_pow_le_pow_left₀ (by omega) hΛ hpow
  intro x
  obtain ⟨hy_norm, hquad, _⟩ := hermitian_quad_eq_sum_eig hA x
  set y : Fin n → ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x
  rw [hquad]
  calc |∑ i : Fin n, hA.eigenvalues i * (y i) ^ 2|
      ≤ ∑ i : Fin n, |hA.eigenvalues i * (y i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |hA.eigenvalues i| * (y i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (y i))]
    _ ≤ ∑ i : Fin n, Λ * (y i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        gcongr
        exact heig i
    _ = Λ * (y ⬝ᵥ y) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = Λ * (x ⬝ᵥ x) := by rw [hy_norm]

private lemma pow_mulVec_norm_sq_le_of_quad_bound {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {L : ℝ} (_hL : 0 ≤ L)
    (hquad : ∀ x : Fin n → ℝ, |x ⬝ᵥ (A *ᵥ x)| ≤ L * (x ⬝ᵥ x))
    (k : ℕ) (x : Fin n → ℝ) :
    (A ^ k *ᵥ x) ⬝ᵥ (A ^ k *ᵥ x) ≤ L ^ (2 * k) * (x ⬝ᵥ x) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUt_mul_U : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have heig : ∀ i : Fin n, |hA.eigenvalues i| ≤ L := by
    intro i
    let ei : Fin n → ℝ := Pi.single i 1
    let xi : Fin n → ℝ := U *ᵥ ei
    obtain ⟨hy_norm, hq, _⟩ := hermitian_quad_eq_sum_eig hA xi
    have hyi : Uᵀ *ᵥ xi = ei := by
      simp only [xi, Matrix.mulVec_mulVec, hUt_mul_U, Matrix.one_mulVec]
    have hei_dot : ei ⬝ᵥ ei = 1 := by
      simp [ei, dotProduct, Pi.single_apply]
    have hxi_dot : xi ⬝ᵥ xi = 1 := by
      rw [← hy_norm]
      simpa [U, hyi] using hei_dot
    have hxi_quad : xi ⬝ᵥ (A *ᵥ xi) = hA.eigenvalues i := by
      rw [hq]
      simp only [U, hyi, ei, Pi.single_apply]
      simp
    have hb := hquad xi
    rw [hxi_quad, hxi_dot, mul_one] at hb
    exact hb
  obtain ⟨hy_norm, _, hpow_eq⟩ := hermitian_quad_eq_sum_eig hA x
  set y : Fin n → ℝ := Uᵀ *ᵥ x
  rw [hpow_eq k]
  calc ∑ i : Fin n, (hA.eigenvalues i) ^ (2 * k) * (y i) ^ 2
      ≤ ∑ i : Fin n, L ^ (2 * k) * (y i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (hA.eigenvalues i) ^ (2 * k) ≤ L ^ (2 * k) := by
          rw [← Even.pow_abs (even_two_mul k)]
          exact pow_le_pow_left₀ (abs_nonneg _) (heig i) (2 * k)
        gcongr
    _ = L ^ (2 * k) * (y ⬝ᵥ y) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = L ^ (2 * k) * (x ⬝ᵥ x) := by rw [hy_norm]

/-! ### Part 7: Deterministic lower bound (`a * k < 1`) -/

private lemma walk_nonneg {n : ℕ} (G : Sample n) (i j : Fin n) :
    0 ≤ walk G i j := by
  unfold walk
  split_ifs
  · norm_num
  · norm_num
  · positivity
  · norm_num

private lemma walk_row_sum {n : ℕ} (G : Sample n) (i : Fin n) :
    ∑ j : Fin n, walk G i j = 1 := by
  unfold walk
  by_cases h0 : degree G i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hsum : ∑ j : Fin n, (if adjacent G i j = true then (degree G i : ℝ)⁻¹ else 0) =
        ((Finset.univ.filter (fun j => adjacent G i j = true)).card : ℝ) * (degree G i : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    change (degree G i : ℝ) * (degree G i : ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0)

private lemma walk_pow_nonneg_and_row_sum {n : ℕ} (G : Sample n) (t : ℕ) :
    (∀ i j : Fin n, 0 ≤ (walk G ^ t) i j) ∧ (∀ i : Fin n, ∑ j : Fin n, (walk G ^ t) i j = 1) := by
  induction t with
  | zero =>
    refine ⟨fun i j => by simp [Matrix.one_apply]; split_ifs <;> norm_num,
      fun i => by simp [Matrix.one_apply]⟩
  | succ t ih =>
    obtain ⟨hnn, hsum⟩ := ih
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (hnn i m) (walk_nonneg G m j)
    · simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ m : Fin n, ∑ j : Fin n, (walk G ^ t) i m * walk G m j
          = ∑ m : Fin n, (walk G ^ t) i m * ∑ j : Fin n, walk G m j := by
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ m : Fin n, (walk G ^ t) i m := by
            refine Finset.sum_congr rfl fun m _ => by rw [walk_row_sum, mul_one]
        _ = 1 := hsum i

private lemma walk_pow_support_card_le {n : ℕ} (G : Sample n) {D : ℝ} (hD : 0 ≤ D)
    (hdeg_pos : ∀ i : Fin n, 0 < degree G i)
    (hdeg_le : ∀ i : Fin n, (degree G i : ℝ) ≤ D) (t : ℕ) (i : Fin n) :
    ((Finset.univ.filter (fun j : Fin n => (walk G ^ t) i j ≠ 0)).card : ℝ) ≤ D ^ t := by
  induction t with
  | zero =>
    have hfilt : Finset.univ.filter (fun j : Fin n => (walk G ^ 0) i j ≠ 0) = {i} := by
      ext j
      simp [Matrix.one_apply, eq_comm]
    rw [hfilt]
    simp
  | succ t ih =>
    set St := Finset.univ.filter (fun m : Fin n => (walk G ^ t) i m ≠ 0)
    have hsub : Finset.univ.filter (fun j : Fin n => (walk G ^ (t + 1)) i j ≠ 0) ⊆
        St.biUnion (fun m => Finset.univ.filter (fun j : Fin n => adjacent G m j = true)) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hnz : ∑ m : Fin n, (walk G ^ t) i m * walk G m j ≠ 0 := by
        simpa [pow_succ, Matrix.mul_apply] using hj.2
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hm1 : (walk G ^ t) i m ≠ 0 := left_ne_zero_of_mul hm
      have hm2 : walk G m j ≠ 0 := right_ne_zero_of_mul hm
      have hadj : adjacent G m j = true := by
        unfold walk at hm2
        have hdm : degree G m ≠ 0 := (hdeg_pos m).ne'
        simp only [hdm, ↓reduceIte] at hm2
        by_contra hfalse
        simp [hfalse] at hm2
      rw [Finset.mem_biUnion]
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    have hcard : (Finset.univ.filter (fun j : Fin n => (walk G ^ (t + 1)) i j ≠ 0)).card ≤
        ∑ m ∈ St, degree G m := by
      calc (Finset.univ.filter (fun j : Fin n => (walk G ^ (t + 1)) i j ≠ 0)).card
          ≤ (St.biUnion (fun m => Finset.univ.filter (fun j : Fin n => adjacent G m j = true))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ m ∈ St, (Finset.univ.filter (fun j : Fin n => adjacent G m j = true)).card :=
            Finset.card_biUnion_le
        _ = ∑ m ∈ St, degree G m := rfl
    calc ((Finset.univ.filter (fun j : Fin n => (walk G ^ (t + 1)) i j ≠ 0)).card : ℝ)
        ≤ ∑ m ∈ St, (degree G m : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ _m ∈ St, D := Finset.sum_le_sum fun m _ => hdeg_le m
      _ = (St.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ t * D := by gcongr
      _ = D ^ (t + 1) := by rw [pow_succ]

private lemma distance_lower_bound_of_deg_bounds {n : ℕ} (hn : 1 ≤ n) (G : Sample n)
    {dmin dmax : ℝ} (hdmin : 0 < dmin)
    (hlo : ∀ i : Fin n, dmin ≤ (degree G i : ℝ))
    (hhi : ∀ i : Fin n, (degree G i : ℝ) ≤ dmax)
    (k : ℕ) (i : Fin n) :
    1 - (dmax ^ k * dmax) / ((n : ℝ) * dmin) ≤ distance G k i := by
  have hdeg_pos : ∀ j : Fin n, 0 < degree G j := fun j => by
    have : (0 : ℝ) < (degree G j : ℝ) := lt_of_lt_of_le hdmin (hlo j)
    exact_mod_cast this
  have hD_nonneg : 0 ≤ dmax := le_trans hdmin.le ((hlo ⟨0, by omega⟩).trans (hhi ⟨0, by omega⟩))
  have hsum_deg_ge : (n : ℝ) * dmin ≤ ∑ j : Fin n, (degree G j : ℝ) := by
    calc (n : ℝ) * dmin = ∑ _j : Fin n, dmin := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, (degree G j : ℝ) := Finset.sum_le_sum fun j _ => hlo j
  have hsum_deg_pos : 0 < ∑ j : Fin n, (degree G j : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) hdmin) hsum_deg_ge
  have hstat_nonneg : ∀ j : Fin n, 0 ≤ stationary G j := fun j =>
    div_nonneg (Nat.cast_nonneg _) hsum_deg_pos.le
  have hstat_sum : ∑ j : Fin n, stationary G j = 1 := by
    unfold stationary
    rw [← Finset.sum_div, div_self hsum_deg_pos.ne']
  have hstat_le : ∀ j : Fin n, stationary G j ≤ dmax / ((n : ℝ) * dmin) := fun j => by
    unfold stationary
    calc (degree G j : ℝ) / (∑ l : Fin n, (degree G l : ℝ))
        ≤ dmax / (∑ l : Fin n, (degree G l : ℝ)) :=
          div_le_div_of_nonneg_right (hhi j) hsum_deg_pos.le
      _ ≤ dmax / ((n : ℝ) * dmin) :=
          div_le_div_of_nonneg_left hD_nonneg (mul_pos (Nat.cast_pos.mpr (by omega)) hdmin)
            hsum_deg_ge
  set S := Finset.univ.filter (fun j : Fin n => (walk G ^ k) i j ≠ 0)
  have hW_sum_S : ∑ j ∈ S, (walk G ^ k) i j = 1 := by
    have h1 := (walk_pow_nonneg_and_row_sum G k).2 i
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  have hsplit_abs : ∑ j : Fin n, |(walk G ^ k) i j - stationary G j| =
      (∑ j ∈ S, |(walk G ^ k) i j - stationary G j|) +
        (∑ j ∈ Sᶜ, |(walk G ^ k) i j - stationary G j|) := by
    rw [← Finset.sum_add_sum_compl S]
  have hpart1 : ∑ j ∈ S, ((walk G ^ k) i j - stationary G j) ≤
      ∑ j ∈ S, |(walk G ^ k) i j - stationary G j| :=
    Finset.sum_le_sum fun j _ => le_abs_self _
  have hpart2 : ∑ j ∈ Sᶜ, |(walk G ^ k) i j - stationary G j| = ∑ j ∈ Sᶜ, stationary G j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (walk G ^ k) i j = 0 := by
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    rw [hj0, zero_sub, abs_neg, abs_of_nonneg (hstat_nonneg j)]
  have hstat_compl : ∑ j ∈ Sᶜ, stationary G j = 1 - ∑ j ∈ S, stationary G j := by
    have := Finset.sum_add_sum_compl S (fun j => stationary G j)
    linarith [hstat_sum]
  have hsum_S_stat : ∑ j ∈ S, stationary G j ≤ (dmax ^ k * dmax) / ((n : ℝ) * dmin) := by
    calc ∑ j ∈ S, stationary G j
        ≤ ∑ _j ∈ S, (dmax / ((n : ℝ) * dmin)) := Finset.sum_le_sum fun j _ => hstat_le j
      _ = (S.card : ℝ) * (dmax / ((n : ℝ) * dmin)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ dmax ^ k * (dmax / ((n : ℝ) * dmin)) := by
          gcongr
          exact walk_pow_support_card_le G hD_nonneg hdeg_pos hhi k i
      _ = (dmax ^ k * dmax) / ((n : ℝ) * dmin) := by ring
  unfold distance
  have h2dist : 2 - 2 * ∑ j ∈ S, stationary G j ≤ ∑ j : Fin n, |(walk G ^ k) i j - stationary G j| := by
    rw [hsplit_abs, hpart2, hstat_compl]
    have hsub : ∑ j ∈ S, ((walk G ^ k) i j - stationary G j) = 1 - ∑ j ∈ S, stationary G j := by
      rw [Finset.sum_sub_distrib, hW_sum_S]
    linarith
  linarith

/-! ### Part 8: Deterministic upper bound (`1 < a * k`) -/

private lemma distance_upper_bound_of_bounds {n : ℕ} (hn : 1 ≤ n) (p : ℝ) (hp : 0 < p)
    (G : Sample n) {dmin dmax Δ Λ : ℝ}
    (hdmin : 0 < dmin) (hΛ : 0 ≤ Λ)
    (hlo : ∀ i : Fin n, dmin ≤ (degree G i : ℝ))
    (hhi : ∀ i : Fin n, (degree G i : ℝ) ≤ dmax)
    (hdev : ∀ i : Fin n, |(degree G i : ℝ) - (n : ℝ) * p| ≤ Δ)
    (hM : ∀ z : Fin n → ℝ, |z ⬝ᵥ (M p G *ᵥ z)| ≤ Λ * (z ⬝ᵥ z))
    {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    distance G k i ≤
      (Λ / dmin + Δ ^ 2 / ((n : ℝ) * p * dmin) + p / dmin) ^ k /
        (2 * Real.sqrt (dmin / ((n : ℝ) * dmax))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_pos_real : ∀ j : Fin n, 0 < (degree G j : ℝ) := fun j =>
    lt_of_lt_of_le hdmin (hlo j)
  have hdeg_pos : ∀ j : Fin n, 0 < degree G j := fun j => by
    exact_mod_cast hdeg_pos_real j
  have hD_pos : 0 < dmax := lt_of_lt_of_le (hdeg_pos_real ⟨0, by omega⟩) (hhi ⟨0, by omega⟩)
  set Sd : ℝ := ∑ j : Fin n, (degree G j : ℝ)
  have hS_pos : 0 < Sd := by
    calc (0 : ℝ) < (n : ℝ) * dmin := mul_pos hn_pos hdmin
      _ = ∑ _j : Fin n, dmin := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Sd := Finset.sum_le_sum fun j _ => hlo j
  have hS_le : Sd ≤ (n : ℝ) * dmax := by
    calc Sd ≤ ∑ _j : Fin n, dmax := Finset.sum_le_sum fun j _ => hhi j
      _ = (n : ℝ) * dmax := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let u : Fin n → ℝ := fun j => Real.sqrt (stationary G j)
  have hu_pos : ∀ j : Fin n, 0 < u j := fun j =>
    Real.sqrt_pos.mpr (div_pos (hdeg_pos_real j) hS_pos)
  have hu_dot : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct]
    have hsq : ∀ j : Fin n, Real.sqrt (stationary G j) * Real.sqrt (stationary G j) = stationary G j :=
      fun j => Real.mul_self_sqrt (div_nonneg (hdeg_pos_real j).le hS_pos.le)
    simp_rw [hsq]
    unfold stationary
    rw [← Finset.sum_div, div_self hS_pos.ne']
  let S : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b => (if adjacent G a b then (1 : ℝ) else 0) /
      (Real.sqrt (degree G a : ℝ) * Real.sqrt (degree G b : ℝ))
  have hS_herm : S.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
    rw [adjacent_symm G b a, mul_comm (Real.sqrt (degree G b : ℝ))]
  let Dhalf : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun a => Real.sqrt (degree G a : ℝ))
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun a => (Real.sqrt (degree G a : ℝ))⁻¹)
  have hD_mul : Dhalf * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun a : Fin n => Real.sqrt (degree G a : ℝ) * (Real.sqrt (degree G a : ℝ))⁻¹) =
        fun _ => 1 := by
      funext a
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hdeg_pos_real a)).ne'
    rw [this, Matrix.diagonal_one]
  have hW_conj : walk G = Dinv * S * Dhalf := by
    ext a b
    simp only [Dinv, Dhalf, Matrix.diagonal_mul, Matrix.mul_diagonal, S, Matrix.of_apply, walk,
      (hdeg_pos a).ne', ↓reduceIte]
    have ha : 0 < Real.sqrt (degree G a : ℝ) := Real.sqrt_pos.mpr (hdeg_pos_real a)
    have hb : 0 < Real.sqrt (degree G b : ℝ) := Real.sqrt_pos.mpr (hdeg_pos_real b)
    by_cases hadj : adjacent G a b = true
    · simp only [hadj, ↓reduceIte]
      field_simp [ha.ne', hb.ne']
      rw [Real.sq_sqrt (hdeg_pos_real a).le, div_self (hdeg_pos_real a).ne']
    · simp [hadj]
  have hW_pow_conj : ∀ m : ℕ, walk G ^ m = Dinv * S ^ m * Dhalf := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have : (fun a : Fin n => (Real.sqrt (degree G a : ℝ))⁻¹ * Real.sqrt (degree G a : ℝ)) =
          fun _ => 1 := by
        funext a
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdeg_pos_real a)).ne'
      rw [this, Matrix.diagonal_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, hW_conj]
      calc (Dinv * S ^ m * Dhalf) * (Dinv * S * Dhalf)
          = Dinv * S ^ m * (Dhalf * Dinv) * S * Dhalf := by simp only [Matrix.mul_assoc]
        _ = Dinv * (S ^ m * S) * Dhalf := by rw [hD_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hSu : S *ᵥ u = u := by
    ext a
    simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, u, stationary]
    have ha : 0 < Real.sqrt (degree G a : ℝ) := Real.sqrt_pos.mpr (hdeg_pos_real a)
    have hSsq : 0 < Real.sqrt Sd := Real.sqrt_pos.mpr hS_pos
    have hterm : ∀ b : Fin n,
        ((if adjacent G a b = true then (1 : ℝ) else 0) /
            (Real.sqrt (degree G a : ℝ) * Real.sqrt (degree G b : ℝ))) *
          Real.sqrt ((degree G b : ℝ) / Sd) =
        (if adjacent G a b = true then (1 : ℝ) else 0) /
          (Real.sqrt (degree G a : ℝ) * Real.sqrt Sd) := by
      intro b
      have hb : 0 < Real.sqrt (degree G b : ℝ) := Real.sqrt_pos.mpr (hdeg_pos_real b)
      rw [Real.sqrt_div (hdeg_pos_real b).le]
      field_simp [ha.ne', hb.ne', hSsq.ne']
    have hsum_eq : ∑ b : Fin n,
        ((if adjacent G a b = true then (1 : ℝ) else 0) /
            (Real.sqrt (degree G a : ℝ) * Real.sqrt (degree G b : ℝ))) *
          Real.sqrt ((degree G b : ℝ) / ∑ i : Fin n, (degree G i : ℝ)) =
        (∑ b : Fin n, (if adjacent G a b = true then (1 : ℝ) else 0)) /
          (Real.sqrt (degree G a : ℝ) * Real.sqrt Sd) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => hterm b
    rw [hsum_eq]
    have hsum_adj : ∑ b : Fin n, (if adjacent G a b = true then (1 : ℝ) else 0) = (degree G a : ℝ) := by
      unfold degree
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases adjacent G a b <;> simp
    rw [hsum_adj, Real.sqrt_div (hdeg_pos_real a).le]
    have hsq : Real.sqrt (degree G a : ℝ) * Real.sqrt (degree G a : ℝ) = (degree G a : ℝ) :=
      Real.mul_self_sqrt (hdeg_pos_real a).le
    change (degree G a : ℝ) / (Real.sqrt (degree G a : ℝ) * Real.sqrt Sd) =
      Real.sqrt (degree G a : ℝ) / Real.sqrt Sd
    field_simp [ha.ne', hSsq.ne']
    rw [Real.sq_sqrt (hdeg_pos_real a).le]
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
  let B : Matrix (Fin n) (Fin n) ℝ := S - P
  have hP_herm : P.IsHermitian := by
    ext a b
    simp [P, Matrix.vecMulVec_apply, mul_comm]
  have hB_herm : B.IsHermitian := by
    ext a b
    simp only [B, Matrix.sub_apply, Matrix.conjTranspose_apply, star_trivial]
    have h1 := congrFun (congrFun hS_herm a) b
    have h2 := congrFun (congrFun hP_herm a) b
    simp only [Matrix.conjTranspose_apply, star_trivial] at h1 h2
    rw [h1, h2]
  have hPP : P * P = P := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ c : Fin n, u a * u c * (u c * u b)
        = u a * (∑ c : Fin n, u c * u c) * u b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = u a * u b := by
          have : ∑ c : Fin n, u c * u c = 1 := hu_dot
          rw [this, mul_one]
  have hSP : S * P = P := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ c : Fin n, S a c * (u c * u b)
        = (∑ c : Fin n, S a c * u c) * u b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = (S *ᵥ u) a * u b := rfl
      _ = u a * u b := by rw [hSu]
  have hPS : P * S = P := by
    have h := congrArg Matrix.conjTranspose hSP
    rw [Matrix.conjTranspose_mul, hP_herm.eq, hS_herm.eq] at h
    exact h
  have hSmP : ∀ t : ℕ, S ^ (t + 1) * P = P := by
    intro t
    induction t with
    | zero => simpa using hSP
    | succ t ih => rw [pow_succ, Matrix.mul_assoc, hSP, ih]
  have hSk_sub_P : ∀ m : ℕ, 1 ≤ m → S ^ m - P = B ^ m := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    induction m' with
    | zero => simp [B]
    | succ m' ih =>
      rw [pow_succ B, ← ih (by omega)]
      simp only [B, Matrix.mul_sub, Matrix.sub_mul, hSmP m', hPS, hPP]
      rw [← pow_succ]
      abel
  set L : ℝ := Λ / dmin + Δ ^ 2 / ((n : ℝ) * p * dmin) + p / dmin
  have hL_nonneg : 0 ≤ L := by positivity
  have hB_quad : ∀ x : Fin n → ℝ, |x ⬝ᵥ (B *ᵥ x)| ≤ L * (x ⬝ᵥ x) := by
    intro x
    let c : ℝ := u ⬝ᵥ x
    let y : Fin n → ℝ := fun a => x a - c * u a
    have huy : u ⬝ᵥ y = 0 := by
      simp only [y, dotProduct, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin n, u a * (c * u a) = c * (u ⬝ᵥ u) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, hu_dot, mul_one]
      exact sub_self _
    have hy_norm_le : y ⬝ᵥ y ≤ x ⬝ᵥ x := by
      have hcalc : y ⬝ᵥ y = x ⬝ᵥ x - c ^ 2 := by
        simp only [y, dotProduct]
        have hexp : ∀ a : Fin n, (x a - c * u a) * (x a - c * u a) =
            x a * x a - 2 * c * (u a * x a) + c ^ 2 * (u a * u a) := fun a => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hux : ∑ a : Fin n, u a * x a = c := rfl
        have huu : ∑ a : Fin n, u a * u a = 1 := hu_dot
        rw [hux, huu]
        ring
      nlinarith [sq_nonneg c]
    have hPy : P *ᵥ y = 0 := by
      ext a
      simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
      calc ∑ b : Fin n, u a * u b * y b
          = u a * (u ⬝ᵥ y) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [huy, mul_zero]
    have hBu : B *ᵥ u = 0 := by
      ext a
      simp only [B, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply]
      have hPu : P *ᵥ u = u := by
        ext b
        simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        calc ∑ j : Fin n, u b * u j * u j
            = u b * (u ⬝ᵥ u) := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = u b := by rw [hu_dot, mul_one]
      rw [hSu, hPu, sub_self]
    have hx_eq : x = y + c • u := by
      ext a; simp [y]
    have hquad_eq : x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (S *ᵥ y) := by
      have hBx : B *ᵥ x = S *ᵥ y := by
        rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hBu, smul_zero, add_zero]
        simp [B, Matrix.sub_mulVec, hPy]
      rw [hBx, hx_eq, add_dotProduct, smul_dotProduct]
      have huSy : u ⬝ᵥ (S *ᵥ y) = 0 := by
        calc u ⬝ᵥ (S *ᵥ y) = (u ᵥ* S) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
          _ = (Sᵀ *ᵥ u) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
          _ = (S *ᵥ u) ⬝ᵥ y := by
              have hSt : Sᵀ = S := by
                simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
              rw [hSt]
          _ = u ⬝ᵥ y := by rw [hSu]
          _ = 0 := huy
      rw [huSy, smul_zero, add_zero]
    rw [hquad_eq]
    let z : Fin n → ℝ := fun a => y a / Real.sqrt (degree G a : ℝ)
    have hz_norm : z ⬝ᵥ z ≤ (y ⬝ᵥ y) / dmin := by
      simp only [z, dotProduct, Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      have ha_sq : Real.sqrt (degree G a : ℝ) * Real.sqrt (degree G a : ℝ) = (degree G a : ℝ) :=
        Real.mul_self_sqrt (hdeg_pos_real a).le
      have hrew : (y a / Real.sqrt (degree G a : ℝ)) * (y a / Real.sqrt (degree G a : ℝ)) =
          (y a * y a) / (degree G a : ℝ) := by
        rw [div_mul_div_comm, ha_sq]
      rw [hrew]
      exact div_le_div_of_nonneg_left (mul_self_nonneg (y a)) hdmin (hlo a)
    have hySy_decomp : y ⬝ᵥ (S *ᵥ y) =
        z ⬝ᵥ (M p G *ᵥ z) + p * (∑ a : Fin n, z a) ^ 2 - p * (z ⬝ᵥ z) := by
      have hadj_eq : ∀ a b : Fin n,
          (if adjacent G a b = true then (1 : ℝ) else 0) =
            M p G a b + p - (if a = b then p else 0) := by
        intro a b
        unfold M X
        by_cases hab : a = b
        · subst hab; simp [adjacent_self]
        · simp [hab, adjacent_eq_sample_edgeOf G hab]
      have hLHS : y ⬝ᵥ (S *ᵥ y) =
          ∑ a : Fin n, ∑ b : Fin n,
            z a * (if adjacent G a b = true then (1 : ℝ) else 0) * z b := by
        simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [hLHS]
      simp_rw [hadj_eq]
      have hsplit : ∀ a b : Fin n,
          z a * (M p G a b + p - (if a = b then p else 0)) * z b =
            z a * (M p G a b * z b) + p * (z a * z b) - (if a = b then p * (z a * z b) else 0) := by
        intro a b
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ a : Fin n, ∑ b : Fin n, z a * (M p G a b * z b) = z ⬝ᵥ (M p G *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have h2 : ∑ a : Fin n, ∑ b : Fin n, p * (z a * z b) = p * (∑ a : Fin n, z a) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have h3 : ∑ a : Fin n, ∑ b : Fin n, (if a = b then p * (z a * z b) else 0) = p * (z ⬝ᵥ z) := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct, Finset.mul_sum]
      rw [h1, h2, h3]
    have hsum_y_sqrt : ∑ a : Fin n, y a * Real.sqrt (degree G a : ℝ) = 0 := by
      have h0 : ∑ a : Fin n, u a * y a = 0 := huy
      have h1 : ∑ a : Fin n, (Real.sqrt (degree G a : ℝ) / Real.sqrt Sd) * y a = 0 := by
        simpa [u, stationary, Real.sqrt_div (hdeg_pos_real _).le] using h0
      have h2 : (∑ a : Fin n, y a * Real.sqrt (degree G a : ℝ)) / Real.sqrt Sd = 0 := by
        rw [Finset.sum_div]
        simpa [div_mul_eq_mul_div, mul_comm] using h1
      exact (div_eq_zero_iff.mp h2).resolve_right (Real.sqrt_pos.mpr hS_pos).ne'
    have hsum_z_sq : (∑ a : Fin n, z a) ^ 2 ≤
        (y ⬝ᵥ y) * ((n : ℝ) * Δ ^ 2 / (((n : ℝ) * p) ^ 2 * dmin)) := by
      have hrew_z : ∑ a : Fin n, z a =
          ∑ a : Fin n, y a * (((n : ℝ) * p - (degree G a : ℝ)) /
            ((n : ℝ) * p * Real.sqrt (degree G a : ℝ))) := by
        have hzero : (∑ a : Fin n, y a * Real.sqrt (degree G a : ℝ)) / ((n : ℝ) * p) = 0 := by
          rw [hsum_y_sqrt, zero_div]
        have hsub : ∑ a : Fin n, z a =
            (∑ a : Fin n, z a) - (∑ a : Fin n, y a * Real.sqrt (degree G a : ℝ)) / ((n : ℝ) * p) := by
          rw [hzero, sub_zero]
        rw [hsub, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hnp_ne : (n : ℝ) * p ≠ 0 := (mul_pos hn_pos hp).ne'
        have ha_ne : Real.sqrt (degree G a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hdeg_pos_real a)).ne'
        have hsq : Real.sqrt (degree G a : ℝ) * Real.sqrt (degree G a : ℝ) = (degree G a : ℝ) :=
          Real.mul_self_sqrt (hdeg_pos_real a).le
        simp only [z]
        field_simp [hnp_ne, ha_ne]
        rw [Real.sq_sqrt (hdeg_pos_real a).le]
      rw [hrew_z]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) y
        (fun a => ((n : ℝ) * p - (degree G a : ℝ)) / ((n : ℝ) * p * Real.sqrt (degree G a : ℝ)))
      have hy_sq : ∑ a : Fin n, y a ^ 2 = y ⬝ᵥ y := by
        simp only [dotProduct, sq]
      rw [hy_sq] at hcs
      have hbound_rhs : ∑ a : Fin n,
            (((n : ℝ) * p - (degree G a : ℝ)) / ((n : ℝ) * p * Real.sqrt (degree G a : ℝ))) ^ 2 ≤
          (n : ℝ) * Δ ^ 2 / (((n : ℝ) * p) ^ 2 * dmin) := by
        calc ∑ a : Fin n,
              (((n : ℝ) * p - (degree G a : ℝ)) / ((n : ℝ) * p * Real.sqrt (degree G a : ℝ))) ^ 2
            ≤ ∑ _a : Fin n, (Δ ^ 2 / (((n : ℝ) * p) ^ 2 * dmin)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [div_pow, mul_pow, Real.sq_sqrt (hdeg_pos_real a).le]
              have hnum : ((n : ℝ) * p - (degree G a : ℝ)) ^ 2 ≤ Δ ^ 2 := by
                have h1 : |(n : ℝ) * p - (degree G a : ℝ)| ≤ Δ := by
                  rw [abs_sub_comm]; exact hdev a
                have h2 : |(n : ℝ) * p - (degree G a : ℝ)| ^ 2 ≤ Δ ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) h1 2
                rwa [sq_abs] at h2
              have hden : ((n : ℝ) * p) ^ 2 * dmin ≤ ((n : ℝ) * p) ^ 2 * (degree G a : ℝ) := by
                gcongr
                exact hlo a
              have hden_pos : 0 < ((n : ℝ) * p) ^ 2 * dmin := by positivity
              exact div_le_div₀ (sq_nonneg Δ) hnum hden_pos hden
          _ = (n : ℝ) * Δ ^ 2 / (((n : ℝ) * p) ^ 2 * dmin) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
      have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun a _ => mul_self_nonneg (y a)
      exact hcs.trans (mul_le_mul_of_nonneg_left hbound_rhs hy_nn)
    have hterm1 : |z ⬝ᵥ (M p G *ᵥ z)| ≤ (Λ / dmin) * (y ⬝ᵥ y) := by
      calc |z ⬝ᵥ (M p G *ᵥ z)|
          ≤ Λ * (z ⬝ᵥ z) := hM z
        _ ≤ Λ * ((y ⬝ᵥ y) / dmin) := by gcongr
        _ = (Λ / dmin) * (y ⬝ᵥ y) := by ring
    have hterm2 : |p * (∑ a : Fin n, z a) ^ 2| ≤
        (Δ ^ 2 / ((n : ℝ) * p * dmin)) * (y ⬝ᵥ y) := by
      rw [abs_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
      calc p * (∑ a : Fin n, z a) ^ 2
          ≤ p * ((y ⬝ᵥ y) * ((n : ℝ) * Δ ^ 2 / (((n : ℝ) * p) ^ 2 * dmin))) := by gcongr
        _ = (Δ ^ 2 / ((n : ℝ) * p * dmin)) * (y ⬝ᵥ y) := by
            have hnp_ne : (n : ℝ) * p ≠ 0 := (mul_pos hn_pos hp).ne'
            field_simp [hnp_ne, hdmin.ne', hp.ne']
    have hterm3 : |p * (z ⬝ᵥ z)| ≤ (p / dmin) * (y ⬝ᵥ y) := by
      have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun a _ => mul_self_nonneg (z a)
      rw [abs_of_nonneg (mul_nonneg hp.le hz_nn)]
      calc p * (z ⬝ᵥ z)
          ≤ p * ((y ⬝ᵥ y) / dmin) := by gcongr
        _ = (p / dmin) * (y ⬝ᵥ y) := by ring
    rw [hySy_decomp]
    calc |z ⬝ᵥ (M p G *ᵥ z) + p * (∑ a : Fin n, z a) ^ 2 - p * (z ⬝ᵥ z)|
        ≤ |z ⬝ᵥ (M p G *ᵥ z) + p * (∑ a : Fin n, z a) ^ 2| + |p * (z ⬝ᵥ z)| := abs_sub _ _
      _ ≤ |z ⬝ᵥ (M p G *ᵥ z)| + |p * (∑ a : Fin n, z a) ^ 2| + |p * (z ⬝ᵥ z)| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ (Λ / dmin) * (y ⬝ᵥ y) + (Δ ^ 2 / ((n : ℝ) * p * dmin)) * (y ⬝ᵥ y) +
            (p / dmin) * (y ⬝ᵥ y) := by linarith
      _ = L * (y ⬝ᵥ y) := by simp only [L]; ring
      _ ≤ L * (x ⬝ᵥ x) := by gcongr
  have hBk_entry : ∀ j : Fin n, (walk G ^ k) i j - stationary G j = (u j / u i) * (B ^ k) i j := by
    intro j
    have hW := congrFun (congrFun (hW_pow_conj k) i) j
    simp only [Dinv, Dhalf, Matrix.diagonal_mul, Matrix.mul_diagonal] at hW
    have hratio : (Real.sqrt (degree G i : ℝ))⁻¹ * Real.sqrt (degree G j : ℝ) = u j / u i := by
      simp only [u, stationary, Real.sqrt_div (hdeg_pos_real _).le]
      have hSsq : Real.sqrt (∑ l : Fin n, (degree G l : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
      have hi_ne : Real.sqrt (degree G i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hdeg_pos_real i)).ne'
      field_simp [hSsq, hi_ne]
    have hW2 : (walk G ^ k) i j = (u j / u i) * (S ^ k) i j := by
      rw [hW, ← hratio]
      ring
    have hstat_u : stationary G j = u j * u j :=
      (Real.mul_self_sqrt (div_nonneg (hdeg_pos_real j).le hS_pos.le)).symm
    have hBk := congrFun (congrFun (hSk_sub_P k hk) i) j
    simp only [Matrix.sub_apply, P, Matrix.vecMulVec_apply] at hBk
    rw [hW2, hstat_u, ← hBk]
    have hui : u i ≠ 0 := (hu_pos i).ne'
    field_simp [hui]
  have hsum_abs_le : ∑ j : Fin n, u j * |(B ^ k) i j| ≤ L ^ k := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u
      (fun j => |(B ^ k) i j|)
    have hu_sq : ∑ j : Fin n, u j ^ 2 = 1 := by
      simpa [dotProduct, sq] using hu_dot
    rw [hu_sq, one_mul] at hcs
    have hrow_eq : ∑ j : Fin n, |(B ^ k) i j| ^ 2 =
        ((B ^ k) *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ ((B ^ k) *ᵥ Pi.single i (1 : ℝ)) := by
      have hBk_symm : (B ^ k)ᵀ = B ^ k := by
        have hBt : Bᵀ = B := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB_herm.eq
        rw [Matrix.transpose_pow, hBt]
      simp only [dotProduct, sq_abs, Matrix.mulVec_single_one, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : (B ^ k) j i = (B ^ k) i j := by
        have := congrFun (congrFun hBk_symm i) j
        simpa [Matrix.transpose_apply] using this
      rw [hij, sq]
    have hnorm := pow_mulVec_norm_sq_le_of_quad_bound hB_herm hL_nonneg hB_quad k (Pi.single i 1)
    have hei_dot : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [hei_dot, mul_one, ← hrow_eq] at hnorm
    have hsq_le : (∑ j : Fin n, u j * |(B ^ k) i j|) ^ 2 ≤ (L ^ k) ^ 2 := by
      calc (∑ j : Fin n, u j * |(B ^ k) i j|) ^ 2
          ≤ ∑ j : Fin n, |(B ^ k) i j| ^ 2 := hcs
        _ ≤ L ^ (2 * k) := hnorm
        _ = (L ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (pow_nonneg hL_nonneg k) hsq_le
  have hui_ge : Real.sqrt (dmin / ((n : ℝ) * dmax)) ≤ u i := by
    refine Real.sqrt_le_sqrt ?_
    unfold stationary
    calc dmin / ((n : ℝ) * dmax)
        ≤ dmin / Sd := div_le_div_of_nonneg_left hdmin.le hS_pos hS_le
      _ ≤ (degree G i : ℝ) / Sd := div_le_div_of_nonneg_right (hlo i) hS_pos.le
  unfold distance
  have hrew_sum : ∑ j : Fin n, |(walk G ^ k) i j - stationary G j| =
      (∑ j : Fin n, u j * |(B ^ k) i j|) / u i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hBk_entry j, abs_mul, abs_of_pos (div_pos (hu_pos j) (hu_pos i))]
    ring
  rw [hrew_sum, div_div]
  calc (∑ j : Fin n, u j * |(B ^ k) i j|) / (u i * 2)
      ≤ L ^ k / (u i * 2) :=
        div_le_div_of_nonneg_right hsum_abs_le (by positivity)
    _ ≤ L ^ k / (2 * Real.sqrt (dmin / ((n : ℝ) * dmax))) := by
        have hpos : 0 < 2 * Real.sqrt (dmin / ((n : ℝ) * dmax)) := by positivity
        refine div_le_div_of_nonneg_left (pow_nonneg hL_nonneg k) hpos ?_
        linarith

/-! ### Part 9: Asymptotic estimates and main theorem -/

private lemma tendsto_rpow_neg_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ c)) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < -c)).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, neg_neg] using h

private lemma tendsto_prob_one_of_compl_tendsto_zero {p : ℕ → ℝ}
    {ev : ∀ n : ℕ, Sample n → Prop}
    (hcompl : Tendsto (fun n : ℕ => probability n (p n) (fun G => ¬ ev n G)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => probability n (p n) (ev n)) atTop (nhds 1) := by
  have heq : (fun n : ℕ => probability n (p n) (ev n)) =
      fun n : ℕ => 1 - probability n (p n) (fun G => ¬ ev n G) := by
    funext n
    have h := prob_compl (p n) (ev n)
    linarith
  rw [heq]
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - probability n (p n) (fun G => ¬ ev n G))
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hcompl
  simpa using h1

private lemma rpow_n_mul_p {a : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (n : ℝ) ^ (a - 1) = (n : ℝ) ^ a := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (n : ℝ) * (n : ℝ) ^ (a - 1)
      = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (a - 1) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 + (a - 1)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ a := by ring_nf

private lemma deg_concentration_compl_tendsto_zero {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ0 : 0 < δ) :
    Tendsto
      (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ ∀ i : Fin n,
          |(degree G i : ℝ) - ((n : ℝ) - 1) * (n : ℝ) ^ (a - 1)| <
            ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ))
      atTop (nhds 0) := by
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / (2 * δ))
  have hs_pos : 0 < (s : ℝ) := lt_trans (by positivity) hs
  have hexp_neg : 1 - 2 * (s : ℝ) * δ < 0 := by
    have h1 : 1 < (s : ℝ) * (2 * δ) := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hs
    linarith
  let C : ℝ := ((s + 1 : ℕ) : ℝ) * ((s : ℝ) ^ (2 * s))
  have hbound : ∀ᶠ n : ℕ in atTop,
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ ∀ i : Fin n,
          |(degree G i : ℝ) - ((n : ℝ) - 1) * (n : ℝ) ^ (a - 1)| <
            ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ) ≤
        C * (n : ℝ) ^ (1 - 2 * (s : ℝ) * δ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set p : ℝ := (n : ℝ) ^ (a - 1)
    have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    have hnp_eq : (n : ℝ) * p = (n : ℝ) ^ a := rpow_n_mul_p hn1
    have hnp_ge1 : 1 ≤ (n : ℝ) * p := by
      rw [hnp_eq]
      exact Real.one_le_rpow hn_ge1 ha0.le
    set t : ℝ := ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ
    have ht_pos : 0 < t := by positivity
    have hnot : (fun G : Sample n => ¬ ∀ i : Fin n,
        |(degree G i : ℝ) - ((n : ℝ) - 1) * p| < t) =
        fun G : Sample n => ∃ i : Fin n, t ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p| := by
      funext G
      simp [not_lt]
    rw [hnot]
    have hprob := prob_bad_deg_le hn1 hp0 hp1 hnp_ge1 ht_pos s
    have ht_pow : t ^ (2 * s) = ((n : ℝ) ^ a) ^ s * (n : ℝ) ^ (2 * (s : ℝ) * δ) := by
      have h1 : (((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ (2 * s) = ((n : ℝ) ^ a) ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hn_pos.le _)]
        have hexp : ((1 : ℝ) / 2) * ((2 * s : ℕ) : ℝ) = (s : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      have h2 : ((n : ℝ) ^ δ) ^ (2 * s) = (n : ℝ) ^ (2 * (s : ℝ) * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; ring
      simp only [t, mul_pow, h1, h2]
    calc probability n p (fun G => ∃ i : Fin n, t ≤ |(degree G i : ℝ) - ((n : ℝ) - 1) * p|)
        ≤ (n : ℝ) * (C * ((n : ℝ) * p) ^ s) / t ^ (2 * s) := hprob
      _ = C * ((n : ℝ) / (n : ℝ) ^ (2 * (s : ℝ) * δ)) := by
          rw [hnp_eq, ht_pow]
          have hna_ne : ((n : ℝ) ^ a) ^ s ≠ 0 := (pow_pos (Real.rpow_pos_of_pos hn_pos a) s).ne'
          field_simp [hna_ne]
      _ = C * (n : ℝ) ^ (1 - 2 * (s : ℝ) * δ) := by
          congr 1
          rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have hzero : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (1 - 2 * (s : ℝ) * δ)) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_of_neg hexp_neg).const_mul C
  refine squeeze_zero' ?_ hbound hzero
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact prob_nonneg (Real.rpow_nonneg hn_pos.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)) _

private lemma trace_concentration_compl_tendsto_zero {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ0 : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ Matrix.trace ((M ((n : ℝ) ^ (a - 1)) G) ^ (2 * r)) <
          ((n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ (2 * r)))
      atTop (nhds 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_neg : -(2 * (r : ℝ) * δ) < 0 := by nlinarith
  let C : ℝ := ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ (2 * r))
  have hbound : ∀ᶠ n : ℕ in atTop,
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ Matrix.trace ((M ((n : ℝ) ^ (a - 1)) G) ^ (2 * r)) <
          ((n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ (2 * r)) ≤
        C * (n : ℝ) ^ (-(2 * (r : ℝ) * δ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set p : ℝ := (n : ℝ) ^ (a - 1)
    have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    have hnp_eq : (n : ℝ) * p = (n : ℝ) ^ a := rpow_n_mul_p hn1
    have hnp_ge1 : 1 ≤ (n : ℝ) * p := by
      rw [hnp_eq]
      exact Real.one_le_rpow hn_ge1 ha0.le
    set Λ : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)
    have hΛ_pos : 0 < Λ := by positivity
    have hnot : (fun G : Sample n => ¬ Matrix.trace ((M p G) ^ (2 * r)) < Λ ^ (2 * r)) =
        fun G : Sample n => Λ ^ (2 * r) ≤ Matrix.trace ((M p G) ^ (2 * r)) := by
      funext G
      simp [not_lt]
    rw [hnot]
    have hmark := markov (n := n) hp0 hp1 (pow_pos hΛ_pos (2 * r))
      (f := fun G => Matrix.trace ((M p G) ^ (2 * r)))
      (fun G => hermitian_trace_even_pow_nonneg (M_isHermitian p G) r)
    have hE := E_trace_M_pow_le (n := n) hr hp0 hp1 hnp_ge1
    have hΛ_pow : Λ ^ (2 * r) = (n : ℝ) * (n : ℝ) ^ (2 * (r : ℝ) * δ) * ((n : ℝ) ^ a) ^ r := by
      have h1 : ((n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ)) ^ (2 * r) =
          (n : ℝ) * (n : ℝ) ^ (2 * (r : ℝ) * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        have hexp : ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((2 * r : ℕ) : ℝ) =
            1 + 2 * (r : ℝ) * δ := by
          push_cast
          field_simp [hr_pos.ne']
        rw [hexp, Real.rpow_add hn_pos, Real.rpow_one]
      have h2 : (((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ (2 * r) = ((n : ℝ) ^ a) ^ r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hn_pos.le _)]
        have hexp : ((1 : ℝ) / 2) * ((2 * r : ℕ) : ℝ) = (r : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
      simp only [Λ, mul_pow, h1, h2]
    calc probability n p (fun G => Λ ^ (2 * r) ≤ Matrix.trace ((M p G) ^ (2 * r)))
        ≤ E n p (fun G => Matrix.trace ((M p G) ^ (2 * r))) / Λ ^ (2 * r) := hmark
      _ ≤ (C * (n : ℝ) * ((n : ℝ) * p) ^ r) / Λ ^ (2 * r) :=
          div_le_div_of_nonneg_right hE (pow_nonneg hΛ_pos.le _)
      _ = C / (n : ℝ) ^ (2 * (r : ℝ) * δ) := by
          rw [hnp_eq, hΛ_pow]
          have hna_ne : ((n : ℝ) ^ a) ^ r ≠ 0 := (pow_pos (Real.rpow_pos_of_pos hn_pos a) r).ne'
          field_simp [hn_pos.ne', hna_ne]
      _ = C * (n : ℝ) ^ (-(2 * (r : ℝ) * δ)) := by
          rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  have hzero : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(2 * (r : ℝ) * δ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_of_neg hexp_neg).const_mul C
  refine squeeze_zero' ?_ hbound hzero
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact prob_nonneg (Real.rpow_nonneg hn_pos.le _)
    (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)) _

private lemma main_lower {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hak : a * (k : ℝ) < 1) :
    Tendsto
      (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
        (fun G => ∀ i : Fin n, 0 < degree G i ∧ 1 - ε < distance G k i))
      atTop (nhds 1) := by
  let δ : ℝ := a / 4
  have hδ0 : 0 < δ := by positivity
  have hdeg_zero := deg_concentration_compl_tendsto_zero ha0 ha1 hδ0
  have hp_valid : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (a - 1) ∧ (n : ℝ) ^ (a - 1) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact ⟨Real.rpow_nonneg hn_pos.le _, Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)⟩
  refine tendsto_prob_one_of_compl_tendsto_zero ?_
  have hsmall1 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ + 1 < (1 / 2 : ℝ) * (n : ℝ) ^ a := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 4))) atTop (nhds 0) :=
      tendsto_rpow_neg_of_neg (by linarith)
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
      tendsto_rpow_neg_of_neg (by linarith)
    have hsum : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(a / 4)) + (n : ℝ) ^ (-a)) atTop (nhds 0) := by
      simpa using h1.add h2
    have hlt := hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 2, hlt] with n hn hlt_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hna_pos : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
    have hmul : ((n : ℝ) ^ (-(a / 4)) + (n : ℝ) ^ (-a)) * (n : ℝ) ^ a < (1 / 2 : ℝ) * (n : ℝ) ^ a :=
      mul_lt_mul_of_pos_right hlt_n hna_pos
    have hlhs : ((n : ℝ) ^ (-(a / 4)) + (n : ℝ) ^ (-a)) * (n : ℝ) ^ a =
        ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ + 1 := by
      rw [add_mul, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      congr 1
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1
      simp only [δ]
      ring
    linarith
  have hsmall2 : ∀ᶠ n : ℕ in atTop,
      ((2 : ℝ) * (n : ℝ) ^ a) ^ k * ((2 : ℝ) * (n : ℝ) ^ a) /
        ((n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ a)) < ε := by
    have hlim : Tendsto (fun n : ℕ => (4 : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (a * (k : ℝ) - 1))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_of_neg (by linarith : a * (k : ℝ) - 1 < 0)).const_mul
        ((4 : ℝ) * (2 : ℝ) ^ k)
    have hlt := hlim.eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop 2, hlt] with n hn hlt_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hna_pos : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
    have heq : ((2 : ℝ) * (n : ℝ) ^ a) ^ k * ((2 : ℝ) * (n : ℝ) ^ a) /
        ((n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ a)) =
        (4 : ℝ) * (2 : ℝ) ^ k * (n : ℝ) ^ (a * (k : ℝ) - 1) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ a) k, ← Real.rpow_mul hn_pos.le]
      have hdiv : (n : ℝ) ^ (a * (k : ℝ)) / (n : ℝ) = (n : ℝ) ^ (a * (k : ℝ) - 1) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
      rw [← hdiv]
      field_simp [hn_pos.ne', hna_pos.ne']
      ring
    rw [heq]
    exact hlt_n
  have hle : ∀ᶠ n : ℕ in atTop,
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ ∀ i : Fin n, 0 < degree G i ∧ 1 - ε < distance G k i) ≤
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ ∀ i : Fin n,
          |(degree G i : ℝ) - ((n : ℝ) - 1) * (n : ℝ) ^ (a - 1)| <
            ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ) := by
    filter_upwards [eventually_ge_atTop 2, hsmall1, hsmall2] with n hn hs1 hs2
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set p : ℝ := (n : ℝ) ^ (a - 1)
    have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    have hnp_eq : (n : ℝ) * p = (n : ℝ) ^ a := rpow_n_mul_p hn1
    refine prob_mono hp0 hp1 fun G hbad => ?_
    contrapose! hbad
    intro i
    have hlo : ∀ j : Fin n, (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (degree G j : ℝ) := fun j => by
      have hj := hbad j
      have habs : |(degree G j : ℝ) - (n : ℝ) ^ a| < (1 / 2 : ℝ) * (n : ℝ) ^ a := by
        calc |(degree G j : ℝ) - (n : ℝ) ^ a|
            = |((degree G j : ℝ) - ((n : ℝ) - 1) * p) - p| := by
              congr 1; rw [← hnp_eq]; ring
          _ ≤ |(degree G j : ℝ) - ((n : ℝ) - 1) * p| + |p| := abs_sub _ _
          _ ≤ |(degree G j : ℝ) - ((n : ℝ) - 1) * p| + 1 := by
              rw [abs_of_nonneg hp0]; linarith
          _ < ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ + 1 := by linarith
          _ < (1 / 2 : ℝ) * (n : ℝ) ^ a := hs1
      linarith [(abs_lt.mp habs).1]
    have hhi : ∀ j : Fin n, (degree G j : ℝ) ≤ 2 * (n : ℝ) ^ a := fun j => by
      have hj := hbad j
      have habs : |(degree G j : ℝ) - (n : ℝ) ^ a| < (1 / 2 : ℝ) * (n : ℝ) ^ a := by
        calc |(degree G j : ℝ) - (n : ℝ) ^ a|
            = |((degree G j : ℝ) - ((n : ℝ) - 1) * p) - p| := by
              congr 1; rw [← hnp_eq]; ring
          _ ≤ |(degree G j : ℝ) - ((n : ℝ) - 1) * p| + |p| := abs_sub _ _
          _ ≤ |(degree G j : ℝ) - ((n : ℝ) - 1) * p| + 1 := by
              rw [abs_of_nonneg hp0]; linarith
          _ < ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ + 1 := by linarith
          _ < (1 / 2 : ℝ) * (n : ℝ) ^ a := hs1
      linarith [(abs_lt.mp habs).2, Real.rpow_pos_of_pos hn_pos a]
    have hpos_i : 0 < degree G i := by
      have : (0 : ℝ) < (degree G i : ℝ) :=
        lt_of_lt_of_le (by positivity) (hlo i)
      exact_mod_cast this
    have hdist := distance_lower_bound_of_deg_bounds hn1 G
      (dmin := (1 / 2 : ℝ) * (n : ℝ) ^ a) (dmax := 2 * (n : ℝ) ^ a)
      (by positivity) hlo hhi k i
    exact ⟨hpos_i, by linarith⟩
  refine squeeze_zero' ?_ hle hdeg_zero
  filter_upwards [hp_valid] with n ⟨hp0, hp1⟩
  exact prob_nonneg hp0 hp1 _

private lemma main_upper {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hak : 1 < a * (k : ℝ)) :
    Tendsto
      (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
        (fun G => ∀ i : Fin n, 0 < degree G i ∧ distance G k i < ε))
      atTop (nhds 1) := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    simp at hak
    linarith
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := min (a / 4) ((a * (k : ℝ) - 1) / (8 * (k : ℝ)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_a : δ ≤ a / 4 := min_le_left _ _
  have hδ_k : δ ≤ (a * (k : ℝ) - 1) / (8 * (k : ℝ)) := min_le_right _ _
  obtain ⟨r0, hr0⟩ := exists_nat_gt ((4 * (k : ℝ)) / (a * (k : ℝ) - 1))
  let r : ℕ := max 1 r0
  have hr1 : 1 ≤ r := le_max_left 1 r0
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_bound : (1 : ℝ) / (2 * (r : ℝ)) < (a * (k : ℝ) - 1) / (8 * (k : ℝ)) := by
    have hr_gt : (4 * (k : ℝ)) / (a * (k : ℝ) - 1) < (r : ℝ) :=
      lt_of_lt_of_le hr0 (by exact_mod_cast le_max_right 1 r0)
    have h1 : 4 * (k : ℝ) < (r : ℝ) * (a * (k : ℝ) - 1) := by
      have := (div_lt_iff₀ (by linarith : 0 < a * (k : ℝ) - 1)).mp hr_gt
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hdeg_zero := deg_concentration_compl_tendsto_zero ha0 ha1 hδ0
  have htr_zero := trace_concentration_compl_tendsto_zero ha0 ha1 hδ0 hr1
  have hsum_zero : Tendsto
      (fun n : ℕ =>
        probability n ((n : ℝ) ^ (a - 1))
          (fun G => ¬ ∀ i : Fin n,
            |(degree G i : ℝ) - ((n : ℝ) - 1) * (n : ℝ) ^ (a - 1)| <
              ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ) +
        probability n ((n : ℝ) ^ (a - 1))
          (fun G => ¬ Matrix.trace ((M ((n : ℝ) ^ (a - 1)) G) ^ (2 * r)) <
            ((n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ (2 * r)))
      atTop (nhds 0) := by
    simpa using hdeg_zero.add htr_zero
  have hp_valid : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ (a - 1) ∧ (n : ℝ) ^ (a - 1) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact ⟨Real.rpow_nonneg hn_pos.le _, Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)⟩
  refine tendsto_prob_one_of_compl_tendsto_zero ?_
  have hsmall1 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ + 1 < (1 / 2 : ℝ) * (n : ℝ) ^ a := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - a / 2)) atTop (nhds 0) :=
      tendsto_rpow_neg_of_neg (by linarith)
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
      tendsto_rpow_neg_of_neg (by linarith)
    have hsum : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - a / 2) + (n : ℝ) ^ (-a)) atTop (nhds 0) := by
      simpa using h1.add h2
    have hlt := hsum.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop 2, hlt] with n hn hlt_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hna_pos : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
    have hmul : ((n : ℝ) ^ (δ - a / 2) + (n : ℝ) ^ (-a)) * (n : ℝ) ^ a <
        (1 / 2 : ℝ) * (n : ℝ) ^ a := mul_lt_mul_of_pos_right hlt_n hna_pos
    have hlhs : ((n : ℝ) ^ (δ - a / 2) + (n : ℝ) ^ (-a)) * (n : ℝ) ^ a =
        ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ + 1 := by
      rw [add_mul, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      congr 1
      rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1
      ring
    linarith
  let α : ℝ := -a / 2 + 1 / (2 * (r : ℝ)) + δ
  have hfinal_exp : (1 : ℝ) / 2 + (k : ℝ) * α < 0 := by
    have h1 : (k : ℝ) * (1 / (2 * (r : ℝ))) < (a * (k : ℝ) - 1) / 8 := by
      have := mul_lt_mul_of_pos_left hr_bound hk_real
      have hrhs : (k : ℝ) * ((a * (k : ℝ) - 1) / (8 * (k : ℝ))) = (a * (k : ℝ) - 1) / 8 := by
        field_simp [hk_real.ne']
      linarith
    have h2 : (k : ℝ) * δ ≤ (a * (k : ℝ) - 1) / 8 := by
      have := mul_le_mul_of_nonneg_left hδ_k hk_real.le
      have hrhs : (k : ℝ) * ((a * (k : ℝ) - 1) / (8 * (k : ℝ))) = (a * (k : ℝ) - 1) / 8 := by
        field_simp [hk_real.ne']
      linarith
    simp only [α]
    linarith
  have hsmall_eps : ∀ᶠ n : ℕ in atTop,
      (12 : ℝ) ^ k * (n : ℝ) ^ ((1 : ℝ) / 2 + (k : ℝ) * α) < ε := by
    have hlim : Tendsto (fun n : ℕ => (12 : ℝ) ^ k * (n : ℝ) ^ ((1 : ℝ) / 2 + (k : ℝ) * α))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_of_neg hfinal_exp).const_mul ((12 : ℝ) ^ k)
    exact hlim.eventually (gt_mem_nhds hε)
  have hle : ∀ᶠ n : ℕ in atTop,
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ ∀ i : Fin n, 0 < degree G i ∧ distance G k i < ε) ≤
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ ∀ i : Fin n,
          |(degree G i : ℝ) - ((n : ℝ) - 1) * (n : ℝ) ^ (a - 1)| <
            ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ) +
      probability n ((n : ℝ) ^ (a - 1))
        (fun G => ¬ Matrix.trace ((M ((n : ℝ) ^ (a - 1)) G) ^ (2 * r)) <
          ((n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ (2 * r)) := by
    filter_upwards [eventually_ge_atTop 2, hsmall1, hsmall_eps] with n hn hs1 hse
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    set p : ℝ := (n : ℝ) ^ (a - 1)
    have hp_pos : 0 < p := Real.rpow_pos_of_pos hn_pos _
    have hp0 : 0 ≤ p := hp_pos.le
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    have hnp_eq : (n : ℝ) * p = (n : ℝ) ^ a := rpow_n_mul_p hn1
    set tdeg : ℝ := ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ
    set Λ : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * (r : ℝ)) + δ) * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)
    have hmono : probability n p (fun G => ¬ ∀ i : Fin n, 0 < degree G i ∧ distance G k i < ε) ≤
        probability n p (fun G =>
          (¬ ∀ i : Fin n, |(degree G i : ℝ) - ((n : ℝ) - 1) * p| < tdeg) ∨
          (¬ Matrix.trace ((M p G) ^ (2 * r)) < Λ ^ (2 * r))) := by
      refine prob_mono hp0 hp1 fun G hbad => ?_
      by_contra hgood
      push Not at hgood
      obtain ⟨hdeg_ok, htr_ok⟩ := hgood
      apply hbad
      intro i
      have hdev : ∀ j : Fin n, |(degree G j : ℝ) - (n : ℝ) * p| ≤ tdeg + 1 := fun j => by
        have hj := hdeg_ok j
        calc |(degree G j : ℝ) - (n : ℝ) * p|
            = |((degree G j : ℝ) - ((n : ℝ) - 1) * p) - p| := by congr 1; ring
          _ ≤ |(degree G j : ℝ) - ((n : ℝ) - 1) * p| + |p| := abs_sub _ _
          _ ≤ tdeg + 1 := by rw [abs_of_nonneg hp0]; linarith
      have hlo : ∀ j : Fin n, (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (degree G j : ℝ) := fun j => by
        have hj := hdev j
        rw [hnp_eq] at hj
        linarith [(abs_le.mp hj).1, hs1]
      have hhi : ∀ j : Fin n, (degree G j : ℝ) ≤ 2 * (n : ℝ) ^ a := fun j => by
        have hj := hdev j
        rw [hnp_eq] at hj
        linarith [(abs_le.mp hj).2, hs1, Real.rpow_pos_of_pos hn_pos a]
      have hpos_i : 0 < degree G i := by
        have : (0 : ℝ) < (degree G i : ℝ) := lt_of_lt_of_le (by positivity) (hlo i)
        exact_mod_cast this
      have hM_quad : ∀ z : Fin n → ℝ, |z ⬝ᵥ (M p G *ᵥ z)| ≤ Λ * (z ⬝ᵥ z) :=
        quad_bound_of_trace_pow hr1 (M_isHermitian p G) (by positivity) htr_ok.le
      have hdist := distance_upper_bound_of_bounds hn1 p hp_pos G
        (dmin := (1 / 2 : ℝ) * (n : ℝ) ^ a) (dmax := 2 * (n : ℝ) ^ a)
        (Δ := tdeg + 1) (Λ := Λ)
        (by positivity) (by positivity) hlo hhi hdev hM_quad hk_pos i
      have htdeg_ge1 : 1 ≤ tdeg := by
        have h1 : 1 ≤ ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow (Real.one_le_rpow hn_ge1 ha0.le) (by norm_num)
        have h2 : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn_ge1 hδ0.le
        simpa [tdeg] using mul_le_mul h1 h2 (by norm_num) (by positivity)
      have hterm1 : Λ / ((1 / 2 : ℝ) * (n : ℝ) ^ a) = 2 * (n : ℝ) ^ α := by
        have h1 : ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ (a / 2) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        have h2 : Λ / (n : ℝ) ^ a = (n : ℝ) ^ α := by
          simp only [Λ, h1, ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos, α]
          congr 1; ring
        calc Λ / ((1 / 2 : ℝ) * (n : ℝ) ^ a) = 2 * (Λ / (n : ℝ) ^ a) := by ring
          _ = 2 * (n : ℝ) ^ α := by rw [h2]
      have hterm2 : (tdeg + 1) ^ 2 / ((n : ℝ) * p * ((1 / 2 : ℝ) * (n : ℝ) ^ a)) ≤
          8 * (n : ℝ) ^ α := by
        have hsq : (tdeg + 1) ^ 2 ≤ 4 * (n : ℝ) ^ (a + 2 * δ) := by
          have h1 : tdeg + 1 ≤ 2 * tdeg := by linarith
          have h2 : (tdeg + 1) ^ 2 ≤ (2 * tdeg) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : (2 * tdeg) ^ 2 = 4 * (n : ℝ) ^ (a + 2 * δ) := by
            have ha2 : (((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ a := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hn_pos.le _)]
              norm_num
            have hd2 : ((n : ℝ) ^ δ) ^ 2 = (n : ℝ) ^ (2 * δ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
              congr 1; push_cast; ring
            calc (2 * tdeg) ^ 2 = 4 * ((((n : ℝ) ^ a) ^ ((1 : ℝ) / 2)) ^ 2 * ((n : ℝ) ^ δ) ^ 2) := by
                  simp only [tdeg]; ring
              _ = 4 * ((n : ℝ) ^ a * (n : ℝ) ^ (2 * δ)) := by rw [ha2, hd2]
              _ = 4 * (n : ℝ) ^ (a + 2 * δ) := by rw [← Real.rpow_add hn_pos]
          linarith
        have hdiv : 4 * (n : ℝ) ^ (a + 2 * δ) / ((n : ℝ) ^ a * ((1 / 2 : ℝ) * (n : ℝ) ^ a)) =
            8 * (n : ℝ) ^ (-a + 2 * δ) := by
          have hden : (n : ℝ) ^ a * ((1 / 2 : ℝ) * (n : ℝ) ^ a) =
              (1 / 2 : ℝ) * (n : ℝ) ^ (2 * a) := by
            have : (n : ℝ) ^ a * (n : ℝ) ^ a = (n : ℝ) ^ (2 * a) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
            linarith
          rw [hden]
          calc 4 * (n : ℝ) ^ (a + 2 * δ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (2 * a))
              = 8 * ((n : ℝ) ^ (a + 2 * δ) / (n : ℝ) ^ (2 * a)) := by ring
            _ = 8 * (n : ℝ) ^ (-a + 2 * δ) := by
                rw [← Real.rpow_sub hn_pos]
                congr 2; ring
        have hexp_le : -a + 2 * δ ≤ α := by
          simp only [α]
          have : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
          linarith
        rw [hnp_eq]
        calc (tdeg + 1) ^ 2 / ((n : ℝ) ^ a * ((1 / 2 : ℝ) * (n : ℝ) ^ a))
            ≤ 4 * (n : ℝ) ^ (a + 2 * δ) / ((n : ℝ) ^ a * ((1 / 2 : ℝ) * (n : ℝ) ^ a)) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = 8 * (n : ℝ) ^ (-a + 2 * δ) := hdiv
          _ ≤ 8 * (n : ℝ) ^ α := by
              gcongr
      have hterm3 : p / ((1 / 2 : ℝ) * (n : ℝ) ^ a) ≤ 2 * (n : ℝ) ^ α := by
        have heq : p / ((1 / 2 : ℝ) * (n : ℝ) ^ a) = 2 * (n : ℝ) ^ (-1 : ℝ) := by
          calc p / ((1 / 2 : ℝ) * (n : ℝ) ^ a) = 2 * ((n : ℝ) ^ (a - 1) / (n : ℝ) ^ a) := by
                simp only [p]; ring
            _ = 2 * (n : ℝ) ^ (-1 : ℝ) := by
                rw [← Real.rpow_sub hn_pos]
                congr 2; ring
        rw [heq]
        have hexp_le : (-1 : ℝ) ≤ α := by
          simp only [α]
          have : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
          linarith
        gcongr
      have hL_le : Λ / ((1 / 2 : ℝ) * (n : ℝ) ^ a) +
          (tdeg + 1) ^ 2 / ((n : ℝ) * p * ((1 / 2 : ℝ) * (n : ℝ) ^ a)) +
          p / ((1 / 2 : ℝ) * (n : ℝ) ^ a) ≤ 12 * (n : ℝ) ^ α := by
        linarith
      have hden_eq : 2 * Real.sqrt (((1 / 2 : ℝ) * (n : ℝ) ^ a) / ((n : ℝ) * (2 * (n : ℝ) ^ a))) =
          ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
        have hna_ne : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hn_pos a).ne'
        have hfrac : ((1 / 2 : ℝ) * (n : ℝ) ^ a) / ((n : ℝ) * (2 * (n : ℝ) ^ a)) =
            (1 / 4 : ℝ) * ((n : ℝ))⁻¹ := by
          field_simp [hna_ne, hn_pos.ne']
          ring
        rw [hfrac, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.sqrt_inv,
          show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.sqrt_eq_rpow]
        ring
      have hdist_lt : distance G k i < ε := by
        calc distance G k i
            ≤ (12 * (n : ℝ) ^ α) ^ k / ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
              rw [← hden_eq]
              refine hdist.trans ?_
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact pow_le_pow_left₀ (by positivity) hL_le k
          _ = (12 : ℝ) ^ k * (n : ℝ) ^ ((1 : ℝ) / 2 + (k : ℝ) * α) := by
              rw [div_inv_eq_mul, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) k,
                ← Real.rpow_mul hn_pos.le]
              calc (12 : ℝ) ^ k * (n : ℝ) ^ (α * (k : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 2)
                  = (12 : ℝ) ^ k * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (α * (k : ℝ))) := by ring
                _ = (12 : ℝ) ^ k * (n : ℝ) ^ ((1 : ℝ) / 2 + (k : ℝ) * α) := by
                    rw [← Real.rpow_add hn_pos]
                    congr 2; ring
          _ < ε := hse
      exact ⟨hpos_i, hdist_lt⟩
    exact hmono.trans (prob_or_le hp0 hp1 _ _)
  refine squeeze_zero' ?_ hle hsum_zero
  filter_upwards [hp_valid] with n ⟨hp0, hp1⟩
  exact prob_nonneg hp0 hp1 _

end OMA_mo_265781

theorem OMA.solution : type_of% @OMA.S_mo_265781.main := by
  intro a ha0 ha1 k ε hε
  exact ⟨fun hak => OMA_mo_265781.main_upper ha0 ha1 hε hak,
    fun hak => OMA_mo_265781.main_lower ha0 ha1 hε hak⟩
