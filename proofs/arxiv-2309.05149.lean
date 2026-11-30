import OMAStatements.S_arxiv_2309_05149

/-!
Take n = (m + 2)^(6k). A k-set has at most one common neighbor in
expectation, while the mean for a (k - 1)-set is at least (m + 2)^3.
Union bounds therefore concentrate both laws on the deterministic
complex of all faces of size less than k.
-/

open scoped BigOperators
open Filter Finset OMA.S_arxiv_2309_05149

namespace MultiNeighborLimit

private theorem exp_congr {I : Type*} [Fintype I] {p : ℝ}
    {f g : (I → Bool) → ℝ} (h : ∀ a, f a = g a) :
    expectation p f = expectation p g := by
  exact congrArg _ (funext h)

private theorem exp_prod {I : Type*} [Fintype I] (p : ℝ) (f : I → Bool → ℝ) :
    expectation p (fun g => ∏ i, f i (g i)) = ∏ i, ∑ b : Bool, weight p b * f i b := by
  classical
  unfold expectation
  simp only [← Finset.prod_mul_distrib]
  have hfin : Fintype.piFinset (fun _ : I => (univ : Finset Bool)) = univ := by
    ext a
    simp
  rw [← hfin]
  exact Finset.sum_prod_piFinset (ι := I) (univ : Finset Bool) (fun i b => weight p b * f i b)

private theorem exp_one {I : Type*} [Fintype I] (p : ℝ) :
    expectation (I := I) p (fun _ => 1) = 1 := by
  simpa [weight, Fintype.sum_bool] using
    exp_prod (I := I) p (fun _ _ => 1)

private theorem exp_mono {I : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : (I → Bool) → ℝ} (h : ∀ a, f a ≤ g a) :
    expectation p f ≤ expectation p g := by
  unfold expectation
  exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a)
    (prod_nonneg (fun i _ => by
      cases hval : a i
      · simpa [weight, hval] using (sub_nonneg.mpr hp')
      · simpa [weight, hval] using hp)))

private theorem exp_sub {I : Type*} [Fintype I] (p : ℝ) (f g : (I → Bool) → ℝ) :
    expectation p (fun a => f a - g a) = expectation p f - expectation p g := by
  simp [expectation, mul_sub, sum_sub_distrib]

private theorem exp_sum {I J : Type*} [Fintype I] (p : ℝ) (s : Finset J)
    (f : J → (I → Bool) → ℝ) :
    expectation p (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, expectation p (f j) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem exp_scale {I : Type*} [Fintype I] (p c : ℝ) (f : (I → Bool) → ℝ) :
    expectation p (fun a => c * f a) = c * expectation p f := by
  unfold expectation
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem prob_nonneg {I : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (E : (I → Bool) → Prop) :
    0 ≤ probability p E := by
  classical
  have hz : expectation (I := I) p (fun _ => 0) = 0 := by simp [expectation]
  rw [← hz]
  exact exp_mono hp hp' (fun a => by by_cases h : E a <;> simp [eventIndicator, h])

private theorem prob_mono {I : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {E F : (I → Bool) → Prop} (h : ∀ a, E a → F a) :
    probability p E ≤ probability p F := by
  classical
  exact exp_mono hp hp' (fun a => by
    by_cases he : E a
    · simp [eventIndicator, he, h a he]
    · by_cases hf : F a <;> simp [eventIndicator, he, hf])

private theorem prob_union {I J : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Finset J) (E : J → (I → Bool) → Prop) :
    probability p (fun a => ∃ j ∈ s, E j a) ≤ ∑ j ∈ s, probability p (E j) := by
  classical
  unfold probability eventIndicator
  rw [← exp_sum]
  apply exp_mono hp hp'
  intro a
  split
  · rename_i h
    obtain ⟨j, hj, he⟩ := h
    calc
      1 = (if E j a then 1 else 0 : ℝ) := by simp [he]
      _ ≤ _ := single_le_sum (f := fun j => if E j a then (1 : ℝ) else 0)
        (fun m _ => by by_cases hem : E m a <;> simp [hem]) hj
  · exact sum_nonneg (fun j _ => by split <;> norm_num)

private theorem prob_all {I : Type*} [Fintype I] (p : ℝ) (s : Finset I) :
    probability p (fun a => ∀ i ∈ s, a i = true) = p ^ s.card := by
  classical
  have hh (a : I → Bool) :
      (eventIndicator (∀ i ∈ s, a i = true)) =
        ∏ i, if i ∈ s then if a i then 1 else 0 else 1 := by
    unfold eventIndicator
    rw [← Finset.prod_filter]
    by_cases h : ∀ i ∈ s, a i = true
    · rw [if_pos h]
      apply Eq.symm
      apply prod_eq_one
      simpa using h
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, ha⟩ := h
      exact Eq.symm (prod_eq_zero (by simpa using hi) (by simp [ha]))
  unfold probability
  calc
    _ = expectation p (fun a => ∏ i, if i ∈ s then if a i then 1 else 0 else 1) :=
      exp_congr hh
    _ = _ := ?_
  rw [exp_prod (I := I) p (fun i b => if i ∈ s then if b then 1 else 0 else 1)]
  calc
    _ = ∏ i : I, if i ∈ s then p else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [hi, weight]
    _ = _ := by rw [← Finset.prod_filter, prod_const]; simp


private theorem probability_complement {I : Type*} [Fintype I] (p : ℝ)
    (E : (I → Bool) → Prop) :
    probability p (fun a => ¬ E a) = 1 - probability p E := by
  classical
  calc
    _ = expectation p (fun a => 1 - eventIndicator (E a)) := by
      apply exp_congr
      intro a
      by_cases h : E a <;> simp [eventIndicator, h]
    _ = _ := by rw [exp_sub, exp_one, probability]

private theorem probability_le_one {I : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (E : (I → Bool) → Prop) :
    probability p E ≤ 1 := by
  rw [← sub_nonneg, ← probability_complement]
  exact prob_nonneg hp hp' _

private theorem delta_bound {I C : Type*} [Fintype I] [DecidableEq C] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (f : (I → Bool) → C) (c : C) (E : Finset C) :
    |probability p (fun a => f a ∈ E) - (if c ∈ E then 1 else 0)| ≤
      probability p (fun a => f a ≠ c) := by
  classical
  by_cases hc : c ∈ E
  · rw [if_pos hc, abs_of_nonpos (sub_nonpos.mpr (probability_le_one hp hp' _)),
      neg_sub, ← probability_complement]
    exact prob_mono hp hp' (fun a h ha => h (ha.symm ▸ hc))
  · rw [if_neg hc, sub_zero, abs_of_nonneg (prob_nonneg hp hp' _)]
    exact prob_mono hp hp' (fun a h ha => hc (ha ▸ h))

private theorem variation_delta {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (f : (A → Bool) → C) (g : (B → Bool) → C) (c : C) :
    0 ≤ variation p q f g ∧
    variation p q f g ≤ probability p (fun a => f a ≠ c) +
      probability q (fun a => g a ≠ c) := by
  classical
  unfold variation
  refine ⟨?_, ciSup_le ?_⟩
  · exact (abs_nonneg _).trans (le_ciSup (Set.finite_range
      (fun E : Finset C => |probability p (fun x => f x ∈ E) -
        probability q (fun x => g x ∈ E)|)).bddAbove (∅ : Finset C))
  · intro E
    let z : ℝ := if c ∈ E then 1 else 0
    have ham := delta_bound hp hp' f c E
    have hbm := delta_bound hq hq' g c E
    let a := probability p (fun a => f a ∈ E)
    let b := probability q (fun a => g a ∈ E)
    change |a - b| ≤ _
    calc
      |a - b| = |(a-z) + -(b-z)| := by ring_nf
      _ ≤ |a-z| + |-(b-z)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; exact add_le_add ham hbm

private theorem neighbor_iff {n : ℕ} (g : Sym2 (Fin n) → Bool)
    (S : Faces n) (v : Fin n) :
    v ∈ neighbors g S ↔ v ∉ S ∧ ∀ u ∈ S, g s(v,u) = true := by
  simp [neighbors]

private theorem neighbors_anti {n : ℕ} (g : Sym2 (Fin n) → Bool)
    {S T : Faces n} (h : S ⊆ T) : neighbors g T ⊆ neighbors g S := by
  intro v hv
  obtain ⟨hv, ha⟩ := (neighbor_iff g T v).mp hv
  exact (neighbor_iff g S v).mpr ⟨fun hvs => hv (h hvs), fun u hu => ha u (h hu)⟩

private theorem neighbors_hit {n : ℕ} (p : ℝ) (S T : Faces n) (hd : Disjoint T S) :
    probability p (fun g => T ⊆ neighbors g S) = (p ^ S.card) ^ T.card := by
  classical
  let edge : Fin n × Fin n → Sym2 (Fin n) := fun a => s(a.1,a.2)
  have hinj : Set.InjOn edge ↑(T ×ˢ S) := by
    intro a ha b hb hab
    change s(a.1,a.2) = s(b.1,b.2) at hab
    rcases Sym2.mk_eq_mk_iff.mp hab with h | h
    · exact h
    · have h1 := (Finset.mem_product.mp ha).1
      have h2 := (Finset.mem_product.mp hb).2
      have he : a.1 = b.2 := congrArg Prod.fst h
      exact False.elim (Finset.disjoint_left.mp hd h1 (he.symm ▸ h2))
  let E := (T ×ˢ S).image edge
  have he (g : Sym2 (Fin n) → Bool) :
      (T ⊆ neighbors g S) ↔ ∀ e ∈ E, g e = true := by
    constructor
    · intro h e he
      obtain ⟨⟨v,u⟩, hvu, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hv, hu⟩ := Finset.mem_product.mp hvu
      exact ((neighbor_iff g S v).mp (h hv)).2 u hu
    · intro h v hv
      exact (neighbor_iff g S v).mpr
        ⟨Finset.disjoint_left.mp hd hv, fun u hu =>
          h _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hv, hu⟩))⟩
  rw [show (fun g => T ⊆ neighbors g S) =
      (fun g => ∀ e ∈ E, g e = true) from funext (fun g => propext (he g)),
    prob_all, Finset.card_image_of_injOn hinj, Finset.card_product, mul_comm T.card S.card, pow_mul]

private noncomputable def hit {n : ℕ} (g : Sym2 (Fin n) → Bool) (S : Faces n)
    (i : Fin n) : ℝ :=
  if i ∈ neighbors g S then 1 else 0

private theorem no_neighbors {n : ℕ} (p : ℝ) (S T : Faces n) (hd : Disjoint T S) :
    probability p (fun g => Disjoint T (neighbors g S)) = (1 - p ^ S.card) ^ T.card := by
  classical
  have hF (g : Sym2 (Fin n) → Bool) :
      (eventIndicator (Disjoint T (neighbors g S))) =
        ∏ i ∈ T, (1 - hit g S i) := by
    unfold eventIndicator
    by_cases h : Disjoint T (neighbors g S)
    · rw [if_pos h]
      exact (prod_eq_one (fun i hi => by simp [hit, fun hz => disjoint_left.mp h hi hz])).symm
    · rw [if_neg h]
      obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp h
      exact (prod_eq_zero hi (by simp [hit, hj])).symm
  have hG (U : Faces n) :
      expectation p (fun g => ∏ i ∈ U, hit g S i) =
        probability p (fun g => U ⊆ neighbors g S) := by
    unfold probability
    apply exp_congr
    intro g
    by_cases h : U ⊆ neighbors g S
    · exact (prod_eq_one (fun i hi => by simp [hit, h hi])).trans (by simp [eventIndicator, h])
    · obtain ⟨i, hi, hj⟩ := not_subset.mp h
      exact (prod_eq_zero hi (by simp [hit, hj])).trans (by simp [eventIndicator, h])
  have hTerm (U : Faces n) (hU : U ∈ T.powerset) :
      expectation p (fun g => (∏ i ∈ U, -hit g S i) * ∏ _i ∈ T \ U, (1 : ℝ)) =
        (∏ _i ∈ U, -(p ^ S.card)) * ∏ _i ∈ T \ U, (1 : ℝ) := by
    simp only [prod_const_one, mul_one]
    have he (g : Sym2 (Fin n) → Bool) :
        (∏ i ∈ U, -hit g S i) = (-1 : ℝ) ^ U.card * ∏ i ∈ U, hit g S i := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl (fun i _ => by ring)
    rw [exp_congr he, exp_scale, hG, neighbors_hit p S U (hd.mono_left (mem_powerset.mp hU)),
      prod_const, ← mul_pow]
    simp
  unfold probability
  calc
    _ = expectation p (fun g => ∏ i ∈ T, (-hit g S i + 1)) :=
      exp_congr (fun g => (hF g).trans (prod_congr rfl (fun i _ => by ring)))
    _ = ∑ U ∈ T.powerset,
      expectation p (fun g => (∏ i ∈ U, -hit g S i) * ∏ _i ∈ T \ U, (1 : ℝ)) := by
        simp_rw [Finset.prod_add, exp_sum]
    _ = ∑ U ∈ T.powerset, (∏ _i ∈ U, -(p ^ S.card)) * ∏ _i ∈ T \ U, (1 : ℝ) :=
      sum_congr rfl hTerm
    _ = _ := by rw [← Finset.prod_add]; simp [add_comm, sub_eq_add_neg]

private theorem prob_false {I : Type*} [Fintype I] (p : ℝ)
    (E : (I → Bool) → Prop) (h : ∀ a, ¬ E a) : probability p E = 0 := by
  classical
  unfold probability expectation
  simp [eventIndicator, h]

private theorem prob_top_face {n k m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hn : 0 < n) (hk : p ^ k ≤ (n : ℝ)⁻¹)
    (S : Faces n) (hS : S.card = k) :
    probability p (fun g => m ≤ (neighbors g S).card) ≤ (m.factorial : ℝ)⁻¹ := by
  classical
  let collection := (univ : Faces n).powersetCard m
  have hbound : ∀ T ∈ collection,
      probability p (fun g => T ⊆ neighbors g S) ≤ ((n : ℝ)⁻¹) ^ m := by
    intro T hT
    have hcard : T.card = m := (mem_powersetCard.mp hT).2
    by_cases hd : Disjoint T S
    · rw [neighbors_hit p S T hd, hS, hcard]
      exact pow_le_pow_left₀ (pow_nonneg hp _) hk _
    · rw [prob_false p _ (fun g hg => hd (disjoint_left.mpr (fun v hv =>
        ((neighbor_iff g S v).mp (hg hv)).1)))]
      positivity
  calc
    _ ≤ probability p (fun g => ∃ T ∈ collection, T ⊆ neighbors g S) := by
      apply prob_mono hp hp'
      intro g hg
      obtain ⟨T, hsub, hT⟩ := exists_subset_card_eq hg
      exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩, hsub⟩
    _ ≤ ∑ T ∈ collection, probability p (fun g => T ⊆ neighbors g S) :=
      prob_union hp hp' _ _
    _ ≤ ∑ _T ∈ collection, ((n : ℝ)⁻¹) ^ m := sum_le_sum hbound
    _ ≤ (m.factorial : ℝ)⁻¹ := by
      simp only [collection, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [inv_pow]
      have hh : (n : ℝ) ^ m ≠ 0 := by positivity
      calc
        (n.choose m : ℝ) * ((n : ℝ) ^ m)⁻¹ ≤
          ((n : ℝ) ^ m / m.factorial) * ((n : ℝ) ^ m)⁻¹ :=
            mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div m n) (by positivity)
        _ = (m.factorial : ℝ)⁻¹ := by field_simp

private theorem prob_missing {n m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Faces n) (hm : m ≤ n) (hs : 2 * (S.card + m) ≤ n) :
    probability p (fun g => (neighbors g S).card < m) ≤
      (n : ℝ) ^ m * Real.exp (-((n : ℝ) / 2 * p ^ S.card)) := by
  classical
  let collection := (univ : Faces n).powersetCard m
  let outside (T : Faces n) := (univ : Faces n) \ (S ∪ T)
  have hbound : ∀ T ∈ collection,
      probability p (fun g => Disjoint (outside T) (neighbors g S)) ≤
        Real.exp (-((n : ℝ) / 2 * p ^ S.card)) := by
    intro T hT
    have hcard : T.card = m := (mem_powersetCard.mp hT).2
    have hd : Disjoint (outside T) S := by
      exact disjoint_left.mpr (fun x hx hxs => (mem_sdiff.mp hx).2 (mem_union_left T hxs))
    have hS : (n : ℝ) / 2 ≤ ((outside T).card : ℝ) := by
      have hu := Finset.card_union_le S T
      have hdiff := Finset.card_le_card_sdiff_add_card (s := (univ : Faces n)) (t := S ∪ T)
      simp only [card_univ, Fintype.card_fin] at hdiff
      change n ≤ (outside T).card + (S ∪ T).card at hdiff
      have : n ≤ (outside T).card * 2 := by omega
      exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast this)
    rw [no_neighbors p S _ hd]
    have hps := pow_nonneg hp S.card
    have hpS : p ^ S.card ≤ 1 := pow_le_one₀ hp hp'
    calc
      _ ≤ (Real.exp (-(p ^ S.card))) ^ (outside T).card :=
        pow_le_pow_left₀ (sub_nonneg.mpr hpS) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(((outside T).card : ℝ) * p ^ S.card)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hS hps))
  calc
    _ ≤ probability p (fun g => ∃ T ∈ collection,
        Disjoint (outside T) (neighbors g S)) := by
      apply prob_mono hp hp'
      intro g hg
      obtain ⟨T, hsub, _, hT⟩ := exists_subsuperset_card_eq
        (subset_univ (neighbors g S)) hg.le (by simpa using hm)
      exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩,
        disjoint_left.mpr (fun i hi hn => (mem_sdiff.mp hi).2 (mem_union_right S (hsub hn)))⟩
    _ ≤ ∑ T ∈ collection, probability p (fun g => Disjoint (outside T) (neighbors g S)) :=
      prob_union hp hp' _ _
    _ ≤ ∑ _T ∈ collection, Real.exp (-((n : ℝ) / 2 * p ^ S.card)) := sum_le_sum hbound
    _ ≤ _ := by
      simp [collection, card_powersetCard, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n m) (by positivity)

private noncomputable def skeleton (n k : ℕ) : Family n :=
  univ.filter (fun S => S.card < k)

private theorem er_bound {n k m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : 0 < k) (hn : 0 < n) (hkn : k ≤ n)
    (hm : m ≤ n) (hs : 2 * ((k-1) + m) ≤ n) (ht : p ^ k ≤ (n : ℝ)⁻¹) :
    probability p (fun g => multipleNeighbor (n := n) m g ≠ skeleton n k) ≤
      (n : ℝ) ^ k / m.factorial +
        (n : ℝ) ^ ((k-1) + m) * Real.exp (-((n : ℝ) / 2 * p ^ (k-1))) := by
  classical
  let top := (univ : Faces n).powersetCard k
  let bot := (univ : Faces n).powersetCard (k-1)
  let topEvent (g : Sym2 (Fin n) → Bool) := ∃ S ∈ top, m ≤ (neighbors g S).card
  let botEvent (g : Sym2 (Fin n) → Bool) := ∃ S ∈ bot, (neighbors g S).card < m
  have hbad (g : Sym2 (Fin n) → Bool) :
      multipleNeighbor m g ≠ skeleton n k → topEvent g ∨ botEvent g := by
    contrapose!
    rintro ⟨htop,hbot⟩
    ext S
    simp only [multipleNeighbor, skeleton, mem_filter, mem_univ, true_and]
    constructor
    · intro hgood
      by_contra! hsize
      obtain ⟨T, hsub, hT⟩ := exists_subset_card_eq hsize
      exact htop ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩,
        hgood.trans (card_le_card (neighbors_anti g hsub))⟩
    · intro hsize
      by_contra! hmiss
      obtain ⟨T, hsub, _, hT⟩ := exists_subsuperset_card_eq
        (subset_univ S) (by omega : S.card ≤ k-1) (by simpa using (Nat.sub_le k 1).trans hkn)
      exact hbot ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩,
        lt_of_le_of_lt (card_le_card (neighbors_anti g hsub)) hmiss⟩
  have htop : probability p topEvent ≤ (n : ℝ) ^ k / m.factorial := by
    calc
      _ ≤ ∑ j ∈ top, probability p (fun g => m ≤ (neighbors g j).card) :=
        prob_union hp hp' _ _
      _ ≤ ∑ _j ∈ top, (m.factorial : ℝ)⁻¹ := sum_le_sum (fun j hj =>
        prob_top_face hp hp' hn ht j (mem_powersetCard.mp hj).2)
      _ ≤ _ := by
        simp [top, card_powersetCard, nsmul_eq_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k) (by positivity)
  have hbot : probability p botEvent ≤
      (n : ℝ) ^ ((k-1)+m) * Real.exp (-((n : ℝ)/2 * p^(k-1))) := by
    calc
      _ ≤ ∑ j ∈ bot, probability p (fun g => (neighbors g j).card < m) :=
        prob_union hp hp' _ _
      _ ≤ ∑ _j ∈ bot, (n : ℝ)^m * Real.exp (-((n : ℝ)/2 * p^(k-1))) := by
        apply sum_le_sum
        intro j hj
        have hcard : j.card = k-1 := (mem_powersetCard.mp hj).2
        simpa [hcard] using prob_missing hp hp' j hm (by simpa [hcard] using hs)
      _ ≤ _ := by
        simp [bot, card_powersetCard, nsmul_eq_mul, pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (k-1)) (by positivity)
  have hu : probability p (fun g => topEvent g ∨ botEvent g) ≤
      probability p topEvent + probability p botEvent := by
    simpa [or_comm] using prob_union hp hp' (univ : Finset Bool) (fun b g =>
      if b then topEvent g else botEvent g)
  exact (prob_mono hp hp' hbad).trans (hu.trans (add_le_add htop hbot))

private theorem lm_bound {n k : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    probability q (fun g => linialMeshulam (n := n) (k := k) g ≠ skeleton n k) ≤
      (n : ℝ) ^ k * q := by
  classical
  have h (g : Slice n k → Bool) :
      linialMeshulam g ≠ skeleton n k → ∃ S ∈ (univ : Finset (Slice n k)), g S = true := by
    contrapose!
    intro he
    ext S
    simp [linialMeshulam, skeleton, he]
  calc
    _ ≤ probability q (fun g => ∃ S ∈ (univ : Finset (Slice n k)), g S = true) :=
      prob_mono hq hq' h
    _ ≤ ∑ S : Slice n k, probability q (fun g => g S = true) := prob_union hq hq' _ _
    _ = ∑ _S : Slice n k, q := sum_congr rfl (fun S _ => by
      simpa using prob_all q {S})
    _ ≤ _ := by
      have hcard : Fintype.card (Slice n k) = n.choose k := by
        let e : Slice n k ≃ ↥((univ : Faces n).powersetCard k) :=
          Equiv.subtypeEquivRight (fun S => by simp)
        rw [Fintype.card_congr e]
        simp
      simp [hcard, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k) hq

private def vertexCount (k m : ℕ) : ℕ := (m+2) ^ (6*k)

private theorem vertexCount_ge (k m : ℕ) (hk : 0 < k) :
    (m+2)^2 ≤ vertexCount k m := by
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem vertexCount_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (vertexCount k) atTop atTop := by
  apply tendsto_atTop_mono (f := fun m : ℕ => m)
  · intro m
    exact (by nlinarith : m ≤ (m+2)^2).trans (vertexCount_ge k m hk)
  · exact tendsto_id

private theorem density_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    (k : ℝ) - 1/2 ≤ density n k ∧ 0 < density n k ∧ density n k ≤ k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hv : 1 / (n : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn'
  have hi : 0 ≤ 1 / (n : ℝ) := by positivity
  unfold density
  constructor
  · linarith
  · constructor <;> linarith

private theorem parameters {n k m : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    (0 ≤ edgeProb n k ∧ edgeProb n k ≤ 1) ∧
    faceProb n k m = (edgeProb n k ^ k) ^ m ∧
    edgeProb n k ^ k ≤ (n : ℝ)⁻¹ := by
  obtain ⟨_, hd, hd'⟩ := density_bounds hn hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  refine ⟨⟨Real.rpow_nonneg hn0 _, ?_⟩, ?_, ?_⟩
  · unfold edgeProb
    exact Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr (inv_nonneg.mpr hd.le))
  · unfold faceProb edgeProb
    rw [← Real.rpow_mul_natCast hn0, ← Real.rpow_mul_natCast hn0]
    congr 1
    ring
  · unfold edgeProb
    rw [← Real.rpow_mul_natCast hn0]
    calc
      _ ≤ (n : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hn'
        rw [neg_mul, neg_le_neg_iff, inv_mul_eq_div]
        exact (le_div_iff₀ hd).mpr (by simpa using hd')
      _ = _ := Real.rpow_neg_one _

private theorem mean_lower (k m : ℕ) (hk : 0 < k) (hn : 2 ≤ vertexCount k m) :
    ((m : ℝ) + 2)^3 ≤ (vertexCount k m : ℝ) * edgeProb (vertexCount k m) k ^ (k-1) := by
  set n := vertexCount k m
  obtain ⟨hhalf, hd, _⟩ := density_bounds hn hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn'
  have hexp : -(1 : ℝ) + (2 * (k : ℝ))⁻¹ ≤
      -(density n k)⁻¹ * ((k-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one, neg_mul, inv_mul_eq_div]
    have h₁ : ((k : ℝ)-1) / density n k ≤ ((k : ℝ)-1) / ((k : ℝ)-1/2) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hhalf
    have h₂ : ((k : ℝ)-1) / ((k : ℝ)-1/2) ≤ 1 - (2 * (k : ℝ))⁻¹ := by
      apply (div_le_iff₀ (by linarith : 0 < (k : ℝ)-1/2)).mpr
      have hpos : 0 < (2 : ℝ) * k := by positivity
      rw [← mul_le_mul_iff_right₀ hpos]
      field_simp
      nlinarith
    linarith
  have hbase : (n : ℝ) ^ ((2 * (k : ℝ))⁻¹ : ℝ) = ((m : ℝ)+2)^3 := by
    dsimp [n, vertexCount]
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by positivity)]
    have he : ((6*k : ℕ) : ℝ) * (2 * (k : ℝ))⁻¹ = (3 : ℝ) := by
      push_cast
      field_simp
      ring
    rw [he]
    exact Real.rpow_natCast _ 3
  calc
    _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) + (2 * (k : ℝ))⁻¹) := by
      conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]
      rw [show (1 : ℝ) + (-1 + (2 * (k : ℝ))⁻¹) = (2 * (k : ℝ))⁻¹ by ring, hbase]
    _ ≤ _ := by
      unfold edgeProb
      rw [← Real.rpow_mul_natCast hn0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' hexp) hn0.le

private theorem factorial_ratio (d : ℕ) :
    Tendsto (fun m : ℕ => ((m : ℝ)+2)^d / m.factorial) atTop (nhds 0) := by
  have hd : Tendsto (fun m : ℕ => (m : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => (2 : ℝ) ^ (d+1) / ((m : ℝ)+2)) atTop (nhds 0) :=
    hd.const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [eventually_ge_atTop (2*d+2)] with m hm
    have hnat : (m-d) ^ (d+1) ≤ m.factorial := by
      have hf := @Nat.factorial_mul_pow_le_factorial (m-(d+1)) (d+1)
      rw [Nat.sub_add_cancel (by omega : d+1 ≤ m),
        show m-(d+1)+1 = m-d by omega] at hf
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hf
    have hbase : ((m : ℝ)+2) / 2 ≤ ((m-d : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : d ≤ m)]
      have hm' : 2 * (d : ℝ) + 2 ≤ m := by exact_mod_cast hm
      linarith
    have hlow : (((m : ℝ)+2)/2)^(d+1) ≤ (m.factorial : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hbase _).trans (by exact_mod_cast hnat)
    have hden : 0 < (m.factorial : ℝ) := by positivity
    have hc : 0 < ((m : ℝ)+2) := by positivity
    apply (div_le_div_iff₀ hden hc).mpr
    calc
      (((m : ℝ)+2)^d) * ((m : ℝ)+2) = ((m : ℝ)+2)^(d+1) := by rw [pow_succ]
      _ = (2 : ℝ)^(d+1) * (((m : ℝ)+2)/2)^(d+1) := by
        rw [← mul_pow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

private theorem tail_exponential {k m : ℕ} (hk : 0 < k)
    (hm : 24*k*(k+1) ≤ m) :
    (vertexCount k m : ℝ)^((k-1)+m) *
      Real.exp (-(((m : ℝ)+2)^3/2)) ≤ Real.exp (-(m : ℝ)) := by
  let x : ℝ := (m : ℝ)+2
  have hx : 2 ≤ x := by
    dsimp [x]
    linarith [show 0 ≤ (m : ℝ) by positivity]
  have hx0 : 0 < x := by linarith
  have h1 : (vertexCount k m : ℝ)^((k-1)+m) =
      Real.exp ((((6*k)*((k-1)+m) : ℕ) : ℝ) * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0, vertexCount, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat]
    simp only [pow_mul, x]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : 24*(k : ℝ)*((k : ℝ)+1) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm : (((k-1)+m : ℕ) : ℝ) ≤ ((k : ℝ)+1)*x := by
    have hp : 0 ≤ (k : ℝ) * m := by positivity
    push_cast [Nat.cast_sub hk]
    dsimp [x]
    nlinarith
  have hfac : 6*(k : ℝ)*((k : ℝ)+1) ≤ x/4 := by dsimp [x]; linarith
  have hE : ((((6*k)*((k-1)+m) : ℕ) : ℝ) * Real.log x) ≤ x^3/4 := by
    push_cast only [Nat.cast_mul, Nat.cast_ofNat]
    calc
      6 * (k : ℝ) * (((k-1)+m : ℕ) : ℝ) * Real.log x ≤
          6 * (k : ℝ) * (((k-1)+m : ℕ) : ℝ) * x :=
        mul_le_mul_of_nonneg_left (Real.log_le_self hx0.le) (by positivity)
      _ ≤ (6*(k : ℝ)*((k : ℝ)+1))*x^2 := by
        calc
          _ ≤ (6*(k : ℝ)*(((k : ℝ)+1)*x))*x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm (by positivity)) hx0.le
          _ = _ := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hfac (sq_nonneg x)
        linarith
  rw [h1, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ (x-2)^2 * (x+2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hbig : (m : ℝ) ≤ x^3/4 := by
    have he : (m : ℝ) = x-2 := by dsimp [x]; ring
    rw [he]
    nlinarith
  change _ + -(x^3/2) ≤ _
  linarith

theorem solve : type_of% @OMA.S_arxiv_2309_05149.main := by
  intro k hk
  refine ⟨vertexCount k, fun m => ?_, vertexCount_limit k hk, ?_⟩
  · exact (by nlinarith [m.zero_le, (m^2).zero_le] : 2 ≤ (m+2)^2).trans (vertexCount_ge k m hk)
  have hpos (m : ℕ) : 2 ≤ vertexCount k m :=
    (by nlinarith [m.zero_le, (m^2).zero_le] : 2 ≤ (m+2)^2).trans (vertexCount_ge k m hk)
  have hN : Tendsto (fun m : ℕ => (vertexCount k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (vertexCount_limit k hk)
  have hExp : Tendsto (fun m : ℕ => Real.exp (-(m : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hFact : Tendsto (fun m : ℕ => (vertexCount k m : ℝ)^k / m.factorial) atTop (nhds 0) := by
    simpa [vertexCount, Nat.cast_pow, Nat.cast_add, ← pow_mul] using
      factorial_ratio (6*k*k)
  have hz : Tendsto (fun m : ℕ => (vertexCount k m : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hN
  have htotal := hFact.add (hExp.add hz)
  simp only [zero_add] at htotal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
  · exact Eventually.of_forall fun m => by
      obtain ⟨⟨hp, hp'⟩, hq, _⟩ := parameters (m := m) (hpos m) hk
      have hq0 : 0 ≤ faceProb (vertexCount k m) k m := by rw [hq]; positivity
      have hq1 : faceProb (vertexCount k m) k m ≤ 1 := by
        rw [hq]
        exact pow_le_one₀ (pow_nonneg hp _) (pow_le_one₀ hp hp')
      exact (variation_delta hp hp' hq0 hq1 _ _ (skeleton (vertexCount k m) k)).1
  · filter_upwards [eventually_ge_atTop (24*k*(k+1) + k+1)] with m hm
    let n := vertexCount k m
    let p := edgeProb n k
    let q := faceProb n k m
    have hn : 2 ≤ n := hpos m
    obtain ⟨⟨hp, hp'⟩, hq, ht⟩ := parameters (m := m) hn hk
    have hq0 : 0 ≤ q := by change 0 ≤ faceProb n k m; rw [hq]; positivity
    have hq1 : q ≤ 1 := by
      change faceProb n k m ≤ 1
      rw [hq]
      exact pow_le_one₀ (pow_nonneg hp _) (pow_le_one₀ hp hp')
    have hmn : m ≤ n := by
      exact (by nlinarith : m ≤ (m+2)^2).trans (vertexCount_ge k m hk)
    have hs : 2*((k-1)+m) ≤ n := by
      have hmk : k ≤ m := by omega
      have hh : 2*((k-1)+m) ≤ 4*m := by omega
      exact hh.trans ((show 4*m ≤ (m+2)^2 by nlinarith [(m^2).zero_le]).trans
        (vertexCount_ge k m hk))
    have hER := er_bound hp hp' hk (by omega : 0 < n) (by omega : k ≤ n) hmn hs ht
    have hLM := lm_bound (n := n) (k := k) hq0 hq1
    have hLow : (n : ℝ)^((k-1)+m) * Real.exp (-((n : ℝ)/2 * p^(k-1))) ≤
        Real.exp (-(m : ℝ)) := by
      have hMean := mean_lower k m hk hn
      change ((m : ℝ)+2)^3 ≤ (n : ℝ) * p^(k-1) at hMean
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        (tail_exponential hk (by omega))
      linarith
    have hLast : (n : ℝ)^k * q ≤ (n : ℝ)⁻¹ := by
      have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
      have hge : k+1 ≤ m := by omega
      have hb : q ≤ ((n : ℝ)⁻¹)^(k+1) := by
        change faceProb n k m ≤ _
        rw [hq]
        exact (pow_le_pow_left₀ (pow_nonneg hp _) ht _).trans
          (pow_le_pow_of_le_one (by positivity) hinv hge)
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      rw [pow_succ, inv_pow]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hn0), one_mul]
    calc
      _ ≤ probability p (fun a => multipleNeighbor (n := n) m a ≠ skeleton n k) +
          probability q (fun a => linialMeshulam a ≠ skeleton n k) :=
        (variation_delta hp hp' hq0 hq1 _ _ (skeleton n k)).2
      _ ≤ _ := by
        change probability p (fun a => multipleNeighbor (n := n) m a ≠ skeleton n k) +
          probability q (fun a => linialMeshulam a ≠ skeleton n k) ≤
            (n : ℝ)^k / m.factorial + (Real.exp (-(m : ℝ)) + (n : ℝ)⁻¹)
        exact (add_le_add (hER.trans (add_le_add (le_refl _) hLow)) (hLM.trans hLast)).trans_eq
          (add_assoc _ _ _)

end MultiNeighborLimit

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05149.main := MultiNeighborLimit.solve
