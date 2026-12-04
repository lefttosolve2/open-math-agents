import OMAStatements.S_mo_514921

open OMA.S_mo_514921 Finset Matrix
open scoped BigOperators
namespace OMA.Binge
variable {N : ℕ}

noncomputable def gate (s : Prop) (t : ℝ) : ℝ := @ite ℝ s (Classical.propDecidable s) t 0
noncomputable def mass {P : Type*} [Fintype P] (μ : P → ℝ) (s : P → Prop) : ℝ := ∑ p, gate (s p) (μ p)
noncomputable def fac (p : ℝ) (d : Bool) : ℝ := if d then p else 1-p
noncomputable def facAt (a : Strategy N) (w d : Turn N → Bool) (i : Turn N) := fac (a (observedHistory w d i)).val (d i)

def seen (h : History N) (j : Turn N) : History N := (j, fun k => if k.val < j.val then h.2 k else none)
def act (h : History N) (j : Turn N) : Bool := ((h.2 j).map Prod.fst).getD false

lemma seen_eq (w d : Turn N → Bool) (i j : Turn N) (h : j.val < i.val) (hp : j.val % 2 = i.val % 2) :
    seen (observedHistory w d i) j = observedHistory w d j := by
  unfold seen observedHistory
  congr 1
  funext k
  by_cases hk : k.val < j.val
  · simp only [if_pos hk, if_pos (lt_trans hk h), hp]
  · simp only [if_neg hk]

lemma act_eq (w d : Turn N → Bool) (i j : Turn N) (h : j.val < i.val) :
    act (observedHistory w d i) j = d j := by
  simp only [act, observedHistory, if_pos h]
  rfl

lemma mass_congr {P : Type*} [Fintype P] (μ : P → ℝ) {s t : P → Prop} (hh : ∀ p, s p ↔ t p) : mass μ s = mass μ t :=
  Finset.sum_congr rfl (fun p _ => by rw [propext (hh p)])

lemma mass_nonneg {P : Type*} [Fintype P] (μ : P → ℝ) (hm : ∀ p, 0 ≤ μ p) (s : P → Prop) : 0 ≤ mass μ s := by
  exact Finset.sum_nonneg (fun p _ => by unfold gate; split <;> simp [hm])

lemma mass_split {P : Type*} [Fintype P] (μ : P → ℝ) (s : P → Prop) (f : P → Bool) :
    mass μ (fun p => s p ∧ f p = true) + mass μ (fun p => s p ∧ f p = false) = mass μ s := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => by by_cases hp : s p <;> cases hf : f p <;> simp [gate, hp, hf])

def Cons (r k : ℕ) (w d : Turn N → Bool) (p : PurePlan N) : Prop :=
  ∀ j : Turn N, j.val < k → j.val % 2 = r → p (observedHistory w d j) = d j

def past (h : History N) (p : PurePlan N) : Prop :=
  ∀ j : Turn N, j.val < h.1.val → j.val % 2 = h.1.val % 2 → p (seen h j) = act h j

lemma past_eq (w d : Turn N → Bool) (i : Turn N) (p : PurePlan N) :
    past (observedHistory w d i) p ↔ Cons (i.val % 2) i.val w d p := by
  constructor <;> intro hh j hj hr
  · simpa [seen_eq w d i j hj hr, act_eq w d i j hj] using hh j hj hr
  · simpa [seen_eq w d i j hj hr, act_eq w d i j hj] using hh j hj hr

noncomputable def beh (μ : PurePlan N → ℝ) (hm : ∀ p, 0 ≤ μ p) : Strategy N := fun h => by
  let x := mass μ (fun p => past h p ∧ p h = true)
  let y := mass μ (fun p => past h p ∧ p h = false)
  have hx : 0 ≤ x := mass_nonneg μ hm _
  have hy : 0 ≤ y := mass_nonneg μ hm _
  refine ⟨x / (x+y), div_nonneg hx (by positivity), ?_⟩
  by_cases e : x + y = 0
  · simp [e]
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm e))).2 (le_add_of_nonneg_right hy)

lemma beh_factor (μ : PurePlan N → ℝ) (hm : ∀ p, 0 ≤ μ p) (h : History N) (d : Bool) :
    mass μ (past h) * fac ((beh μ hm h).val) d = mass μ (fun p => past h p ∧ p h = d) := by
  let x := mass μ (fun p => past h p ∧ p h = true)
  let y := mass μ (fun p => past h p ∧ p h = false)
  have hx : 0 ≤ x := mass_nonneg μ hm _
  have hy : 0 ≤ y := mass_nonneg μ hm _
  rw [← mass_split μ (past h) (fun p => p h)]
  change (x+y) * fac (x/(x+y)) d = _
  cases d
  · change (x+y) * (1-x/(x+y)) = y
    by_cases e : x+y = 0
    · rw [e, zero_mul]; linarith
    · field_simp; ring
  · change (x+y) * (x/(x+y)) = x
    by_cases e : x+y = 0
    · rw [e, zero_mul]; linarith
    · field_simp

lemma cons_succ (w d : Turn N → Bool) (i : Turn N) (r : ℕ) (p : PurePlan N) :
    Cons r (i.val+1) w d p ↔ Cons r i.val w d p ∧ (i.val % 2 = r → p (observedHistory w d i) = d i) := by
  constructor
  · intro hh
    exact ⟨fun j hj => hh j (by omega), hh i (by omega)⟩
  · rintro ⟨hh, hi⟩ j hj hr
    by_cases hj' : j.val < i.val
    · exact hh j hj' hr
    · have e : j = i := Fin.ext (by omega)
      subst j
      exact hi hr

lemma beh_prefix (μ : PurePlan N → ℝ) (hm : ∀ p, 0 ≤ μ p) (ht : ∑ p, μ p = 1)
    (w d : Turn N → Bool) (r k : ℕ) (hk : k ≤ 2*N) :
    (∏ i ∈ Finset.univ.filter (fun i : Turn N => i.val < k ∧ i.val % 2 = r), facAt (beh μ hm) w d i) = mass μ (Cons r k w d) := by
  classical
  induction k with
  | zero => simp [mass, gate, Cons, ht]
  | succ k ih =>
    let i : Turn N := ⟨k, by omega⟩
    have e (j : Turn N) : j.val < k+1 ↔ j = i ∨ j.val < k := by
      constructor
      · intro hh
        by_cases h : j.val < k
        · exact Or.inr h
        · exact Or.inl (Fin.ext (by change j.val = k; omega))
      · rintro (rfl | hj)
        · simp [i]
        · exact Nat.lt_succ_of_lt hj
    have hc (p : PurePlan N) := cons_succ w d i r p
    by_cases hi : i.val % 2 = r
    · have hf : (Finset.univ.filter (fun j : Turn N => j.val < k+1 ∧ j.val % 2 = r)) =
          insert i (Finset.univ.filter (fun j : Turn N => j.val < k ∧ j.val % 2 = r)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, e]
        by_cases hh : j = i <;> simp_all
      have hp (p : PurePlan N) : past (observedHistory w d i) p ↔ Cons r k w d p := by
        simpa only [hi] using past_eq w d i p
      rw [hf, Finset.prod_insert (by simp [i]), ih (by omega), mul_comm, ← mass_congr μ hp, facAt, beh_factor]
      apply mass_congr
      intro p
      rw [hp]
      simpa only [hi, true_implies] using (hc p).symm
    · have hf : (Finset.univ.filter (fun j : Turn N => j.val < k+1 ∧ j.val % 2 = r)) =
          (Finset.univ.filter (fun j : Turn N => j.val < k ∧ j.val % 2 = r)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
        by_cases hh : j = i <;> simp_all
      rw [hf, ih (by omega)]
      apply mass_congr
      intro p
      simpa [hi] using (hc p).symm

lemma fac_nonneg (p : Set.Icc (0 : ℝ) 1) (d : Bool) : 0 ≤ fac p.val d := by
  cases d
  · exact sub_nonneg.mpr p.property.2
  · exact p.property.1

lemma fac_sum (p : ℝ) : ∑ b : Bool, fac p b = 1 := by simp [fac]

noncomputable def mix (a : Strategy N) (p : PurePlan N) : ℝ := ∏ h, fac (a h).val (p h)

lemma mix_simplex (a : Strategy N) : mix a ∈ stdSimplex ℝ (PurePlan N) := by
  classical
  refine ⟨fun p => Finset.prod_nonneg (fun h _ => fac_nonneg (a h) (p h)), ?_⟩
  unfold mix
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  simp only [fac_sum, Finset.prod_const_one]

lemma mix_mass (a : Strategy N) (w d : Turn N → Bool) (s : Finset (Turn N)) :
    mass (mix a) (fun p => ∀ i ∈ s, p (observedHistory w d i) = d i) = ∏ i ∈ s, facAt a w d i := by
  classical
  have hinj : Function.Injective (observedHistory w d) := fun i j e => congrArg Prod.fst e
  let g : History N → Bool → ℝ := fun h b => gate (∀ i ∈ s, observedHistory w d i = h → b = d i) (fac (a h).val b)
  have hg (p : PurePlan N) : gate (∀ i ∈ s, p (observedHistory w d i) = d i) (mix a p) = ∏ h, g h (p h) := by
    unfold gate
    split_ifs with hp
    · apply Finset.prod_congr rfl
      intro h _
      have h' : ∀ i ∈ s, observedHistory w d i = h → p h = d i := by
        rintro i hi rfl
        exact hp i hi
      exact (if_pos h').symm
    · push Not at hp
      obtain ⟨i, hi, hp⟩ := hp
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (observedHistory w d i))
      exact if_neg (fun H => hp (H i hi rfl))
  unfold mass
  simp_rw [hg]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h => h ∈ s.image (observedHistory w d))]
  have hd : (∏ h ∈ Finset.univ.filter (fun h => h ∉ s.image (observedHistory w d)), ∑ b : Bool, g h b) = 1 := by
    apply Finset.prod_eq_one
    intro h hh
    have hn := (Finset.mem_filter.mp hh).2
    have h' (b : Bool) : ∀ i ∈ s, observedHistory w d i = h → b = d i := by
      intro i hi he
      exact (hn (Finset.mem_image.mpr ⟨i, hi, he⟩)).elim
    simpa only [g, gate, if_pos (h' _)] using fac_sum (a h).val
  rw [hd, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_image hinj.injOn]
  apply Finset.prod_congr rfl
  intro i hi
  have hh (b : Bool) : (∀ j ∈ s, observedHistory w d j = observedHistory w d i → b = d j) ↔ b = d i := by
    refine ⟨fun H => H i hi rfl, ?_⟩
    intro hb j hj e
    rwa [hinj e]
  simp only [g, gate, hh, facAt]
  simp

lemma filter_cons (r : ℕ) (w d : Turn N → Bool) (p : PurePlan N) :
    (∀ i ∈ Finset.univ.filter (fun i : Turn N => i.val < 2*N ∧ i.val % 2 = r),
        p (observedHistory w d i) = d i) ↔ Cons r (2*N) w d p := by
  simp only [Cons, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

lemma mix_realizes (a : Strategy N) (w d : Turn N → Bool) (r : ℕ) :
    (∏ i ∈ Finset.univ.filter (fun i : Turn N => i.val < 2*N ∧ i.val % 2 = r), facAt a w d i) =
      mass (mix a) (Cons r (2*N) w d) := by
  rw [← mix_mass]
  exact mass_congr _ (filter_cons r w d)

lemma split_turn (a b : Strategy N) (w d : Turn N → Bool) :
    (∏ i : Turn N,
        let h := observedHistory w d i
        let p : ℝ := if i.val % 2 = 0 then (a h).val else (b h).val
        if d i = true then p else 1 - p) =
    (∏ i ∈ Finset.univ.filter (fun i : Turn N => i.val < 2*N ∧ i.val % 2 = 0), facAt a w d i) *
    (∏ i ∈ Finset.univ.filter (fun i : Turn N => i.val < 2*N ∧ i.val % 2 = 1), facAt b w d i) := by
  have hp (i : Turn N) : (¬i.val % 2 = 0) ↔ i.val % 2 = 1 := by omega
  simp only [Fin.isLt, true_and, ← hp]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Turn N => i.val % 2 = 0)]
  congr 1 <;> apply Finset.prod_congr rfl
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact congrArg (fun p => fac p (d i)) (if_pos e)
  · intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact congrArg (fun p => fac p (d i)) (if_neg e)

lemma orders_pos (N : ℕ) : 0 < (balancedOrders N).card := by
  classical
  let f : Fin N ↪ Turn N := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (fun k : Turn N => k.val) h)⟩
  let S := Finset.univ.map f
  apply Finset.card_pos.mpr
  refine ⟨fun i => decide (i ∈ S), ?_⟩
  have hh : (Finset.univ.filter (fun i : Turn N => decide (i ∈ S) = true)) = S := by ext i; simp
  unfold balancedOrders
  rw [Finset.mem_filter, hh]
  exact ⟨Finset.mem_univ _, by simp [S]⟩

lemma observed_congr (w d e : Turn N → Bool) (i : Turn N)
    (h : ∀ j : Turn N, j.val < i.val → d j = e j) :
    observedHistory w d i = observedHistory w e i := by
  unfold observedHistory
  congr 1
  funext j
  by_cases hj : j.val < i.val
  · simp only [if_pos hj, h j hj]
  · simp only [if_neg hj]

lemma pure_unique (w : Turn N → Bool) (a b : PurePlan N) :
    ∃! d : Turn N → Bool, ∀ i, d i = (if i.val % 2 = 0 then a else b) (observedHistory w d i) := by
  let P (d : Turn N → Bool) (i : Turn N) := (if i.val % 2 = 0 then a else b) (observedHistory w d i)
  let F (d : Turn N → Bool) (i : Turn N) := Bool.xor (d i) (P d i)
  have inj : Function.Injective F := by
    intro d e h
    funext i
    suffices ∀ k : ℕ, ∀ i : Turn N, i.val = k → d i = e i from this i.val i rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      have hh : observedHistory w d i = observedHistory w e i := observed_congr w d e i (fun j hj => ih j.val (by omega) j rfl)
      have hp : P d i = P e i := congrArg (if i.val % 2 = 0 then a else b) hh
      have he := congrFun h i
      change Bool.xor (d i) (P d i) = Bool.xor (e i) (P e i) at he
      rw [hp] at he
      cases hd : d i <;> cases he' : e i <;> cases hq : P e i <;> simp_all
  obtain ⟨d, hd⟩ := (Finite.injective_iff_surjective.mp inj) (fun _ => false)
  have hEquiv (d : Turn N → Bool) : F d = (fun _ => false) ↔ ∀ i, d i = P d i := by
    rw [funext_iff]
    exact forall_congr' (fun i => by change Bool.xor (d i) (P d i) = false ↔ _; cases d i <;> cases P d i <;> decide)
  exact ⟨d, (hEquiv d).mp hd, fun e he => inj ((hEquiv e).mpr he |>.trans hd.symm)⟩

lemma shifted_bounds (a b : PurePlan N) : 1 ≤ shiftedPayoff a b ∧ shiftedPayoff a b ≤ 3 := by
  classical
  choose d hd hu using fun w : Turn N → Bool => pure_unique w a b
  unfold shiftedPayoff
  have hs (w : Turn N → Bool) :
      (∑ e : Turn N → Bool, if ∀ i : Turn N, e i = (if i.val % 2 = 0 then a else b) (observedHistory w e i)
        then (terminalPayoff w e : ℚ) else 0) = (terminalPayoff w (d w) : ℚ) := by
    rw [Finset.sum_eq_single (d w)]
    · rw [if_pos (hd w)]
    · intro e he hne
      exact if_neg (fun H => hne (hu w e H))
    · simp
  simp_rw [hs]
  have hlow (w : Turn N → Bool) : -(1:ℚ) ≤ (terminalPayoff w (d w) : ℚ) := by
    unfold terminalPayoff
    dsimp only
    split_ifs <;> norm_num
  have hhigh (w : Turn N → Bool) : (terminalPayoff w (d w) : ℚ) ≤ 1 := by
    unfold terminalPayoff
    dsimp only
    split_ifs <;> norm_num
  have hc : (0:ℚ) < (balancedOrders N).card := by exact_mod_cast orders_pos N
  constructor
  · have h := Finset.sum_le_sum (s := balancedOrders N) (fun w _ => hlow w)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h
    have hh : -(1:ℚ) ≤ (∑ w ∈ balancedOrders N, (terminalPayoff w (d w) : ℚ)) / (balancedOrders N).card := (le_div_iff₀ hc).mpr (by simpa using h)
    linarith
  · have h := Finset.sum_le_sum (s := balancedOrders N) (fun w _ => hhigh w)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have hh : (∑ w ∈ balancedOrders N, (terminalPayoff w (d w) : ℚ)) / (balancedOrders N).card ≤ 1 := (div_le_iff₀ hc).mpr (by simpa using h)
    linarith

noncomputable def game {α : Type*} [Fintype α] (M : α → α → ℚ) (x y : α → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * y j * (M i j : ℝ)

lemma mass_mul {P Q : Type*} [Fintype P] [Fintype Q] (x : P → ℝ) (y : Q → ℝ)
    (S : P → Prop) (T : Q → Prop) (t : ℝ) :
    mass x S * mass y T * t = ∑ p, ∑ q, x p * y q * gate (S p ∧ T q) t := by
  classical
  unfold mass
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : S p <;> by_cases h' : T q <;> simp [gate, h, h']

lemma cons_pair (a b : PurePlan N) (w d : Turn N → Bool) :
    Cons 0 (2*N) w d a ∧ Cons 1 (2*N) w d b ↔
    ∀ i : Turn N, d i = (if i.val % 2 = 0 then a else b) (observedHistory w d i) := by
  constructor
  · rintro ⟨ha, hb⟩ i
    by_cases h : i.val % 2 = 0
    · simpa [h] using (ha i i.isLt h).symm
    · have h1 : i.val % 2 = 1 := by omega
      simpa [h] using (hb i i.isLt h1).symm
  · intro h
    constructor <;> intro i hi hr <;> simpa [hr] using (h i).symm

lemma game_bridge (a b : Strategy N) (x y : PurePlan N → ℝ)
    (hx : x ∈ stdSimplex ℝ (PurePlan N)) (hy : y ∈ stdSimplex ℝ (PurePlan N))
    (h : ∀ w d : Turn N → Bool,
      (∏ i : Turn N,
        let h := observedHistory w d i
        let p : ℝ := if i.val % 2 = 0 then (a h).val else (b h).val
        if d i = true then p else 1 - p) = mass x (Cons 0 (2*N) w d) * mass y (Cons 1 (2*N) w d)) :
    2 + expectedPayoff a b = game shiftedPayoff x y := by
  classical
  let L (w d : Turn N → Bool) (p q : PurePlan N) : ℝ :=
    gate (∀ i : Turn N, d i = (if i.val % 2 = 0 then p else q) (observedHistory w d i)) (terminalPayoff w d : ℝ)
  have hmat (p q : PurePlan N) : (shiftedPayoff p q : ℝ) = 2 + (∑ w ∈ balancedOrders N, ∑ d, L w d p q) / (balancedOrders N).card := by
    unfold shiftedPayoff
    push_cast
    congr 2
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro d _
    unfold L gate
    split_ifs <;> norm_cast
  have hconst : (∑ p, ∑ q, x p * y q * (2:ℝ)) = 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hy.2, hx.2, one_mul]
  unfold expectedPayoff game
  simp_rw [h, mass_mul, cons_pair, hmat, mul_add, Finset.sum_add_distrib, hconst]
  congr 1
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  change (∑ w ∈ balancedOrders N, ∑ d, ∑ p, ∑ q, x p * y q * L w d p q) = _
  calc
    _ = ∑ p, ∑ w ∈ balancedOrders N, ∑ d, ∑ q, x p * y q * L w d p q := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Turn N → Bool))) (t := (Finset.univ : Finset (PurePlan N)))]
      exact Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ w ∈ balancedOrders N, ∑ d, x p * y q * L w d p q := by
      apply Finset.sum_congr rfl
      intro p _
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Turn N → Bool))) (t := (Finset.univ : Finset (PurePlan N)))]
      exact Finset.sum_comm

section
variable {α γ : Type*} [Fintype α] [Fintype γ]

lemma gsaddle [Nonempty α] (M : α → α → ℚ) :
    ∃ x ∈ stdSimplex ℝ α, ∃ y ∈ stdSimplex ℝ α,
      ∀ x' ∈ stdSimplex ℝ α, ∀ y' ∈ stdSimplex ℝ α,
        game M x' y ≤ game M x y ∧ game M x y ≤ game M x y' := by
  classical
  obtain ⟨i⟩ := ‹Nonempty α›
  have hn : (stdSimplex ℝ α).Nonempty := ⟨_, single_mem_stdSimplex ℝ i⟩
  have c := convex_stdSimplex ℝ α
  have k := isCompact_stdSimplex ℝ α
  have ca (y : α → ℝ) : Continuous (fun x => game M x y) := by unfold game; fun_prop
  have cb (x : α → ℝ) : Continuous (game M x) := by unfold game; fun_prop
  have qa (y : α → ℝ) : ConcaveOn ℝ (stdSimplex ℝ α) (fun x => game M x y) := by
    refine ⟨c, ?_⟩
    intro x hx z hz a b ha hb hab
    apply le_of_eq
    simp only [game, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have qb (x : α → ℝ) : ConvexOn ℝ (stdSimplex ℝ α) (game M x) := by
    refine ⟨c, ?_⟩
    intro y hy z hz a b ha hb hab
    apply le_of_eq
    simp only [game, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ i j, x i * (a * y j + b * z j) * (M i j : ℝ) =
      a * (x i * y j * (M i j : ℝ)) + b * (x i * z j * (M i j : ℝ)) by intros; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨y, hy, x, hx, hs⟩ := Sion.exists_isSaddlePointOn
    (f := fun y x => game M x y) hn c k
    (fun x _ => (cb x).continuousOn.lowerSemicontinuousOn)
    (fun x _ => (qb x).quasiconvexOn) c hn k
    (fun y _ => (ca y).continuousOn.upperSemicontinuousOn)
    (fun y _ => (qa y).quasiconcaveOn)
  exact ⟨x, hx, y, hy, fun x' hx' y' hy' => ⟨hs y hy x' hx', hs y' hy' x hx⟩⟩

noncomputable def ev (a : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [← Finset.mul_sum, mul_left_comm]

lemma ev_symm (a x : α → ℝ) : ev a x = ev x a := by simp [ev, mul_comm]

lemma linear_repr (f : (α → ℝ) →ₗ[ℝ] ℝ) : ∃ x : α → ℝ, ∀ a, f a = ev a x := by
  classical
  refine ⟨fun i => f (Pi.single i 1), fun a => ?_⟩
  have e : (∑ i : α, a i • Pi.single i (1 : ℝ)) = a := by
    ext j
    simp [Pi.single_apply, mul_ite]
  rw [← e, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [e]
  rfl

lemma active_span (A : γ → α → ℝ) (b : γ → ℝ) (c : (α → ℝ) →ₗ[ℝ] ℝ)
    (t : ℝ) (x : α → ℝ)
    (hmin : ∀ y, (∀ j, b j ≤ ev (A j) y) → t ≤ c y)
    (hx : x ∈ Set.extremePoints ℝ {y | (∀ j, b j ≤ ev (A j) y) ∧ c y = t}) :
    Submodule.span ℝ {a | ∃ j, ev (A j) x = b j ∧ A j = a} = ⊤ := by
  classical
  by_contra hproper
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hproper)
  obtain ⟨v, hv⟩ := linear_repr f
  have hvne : v ≠ 0 := by
    intro h
    apply hf
    ext a
    simp [hv, h]
  have hact (j : γ) (hj : ev (A j) x = b j) : ev (A j) v = 0 := by
    rw [← hv]
    exact hker (Submodule.subset_span ⟨j, hj, rfl⟩)
  let U : Set ℝ := ⋂ j : γ, if ev (A j) x = b j then Set.univ else {z | b j < ev (A j) x + z * ev (A j) v}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt continuous_const (by fun_prop)
  have hx' := hx.1
  change (∀ j, b j ≤ ev (A j) x) ∧ c x = t at hx'
  have h0 : (0:ℝ) ∈ U := by
    apply Set.mem_iInter.mpr
    intro j
    split_ifs with hj
    · trivial
    · simpa using lt_of_le_of_ne (hx'.1 j) (Ne.symm hj)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let e := r / 2
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e < r := by dsimp [e]; linarith
  have hfeas (z : ℝ) (hz : |z| < r) (j : γ) : b j ≤ ev (A j) (x + z • v) := by
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hj : ev (A j) x = b j
    · simp [hj, hact j hj]
    · have hz' : z ∈ Metric.ball (0 : ℝ) r := by simpa [Real.dist_eq] using hz
      have hh := Set.mem_iInter.mp (hball hz' : z ∈ U) j
      rw [if_neg hj] at hh
      exact le_of_lt hh
  have hp := hfeas e (by simpa [abs_of_pos he] using he')
  have hm := hfeas (-e) (by simpa [abs_of_pos he] using he')
  have hcp := hmin _ hp
  have hcm := hmin _ hm
  simp only [map_add, map_smul, smul_eq_mul, hx'.2, neg_mul] at hcp hcm
  have hz : e * c v = 0 := by linarith
  have hxp : x + e • v ∈ {y | (∀ j, b j ≤ ev (A j) y) ∧ c y = t} :=
    ⟨hp, by simp [hx'.2, hz]⟩
  have hxm : x + (-e) • v ∈ {y | (∀ j, b j ≤ ev (A j) y) ∧ c y = t} :=
    ⟨hm, by simp [hx'.2, hz]⟩
  have hmid : x ∈ openSegment ℝ (x + e • v) (x + (-e) • v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hh := hx.2 hxp hxm hmid
  apply hvne
  ext i
  have hi := congrFun hh i
  change x i + e * v i = x i at hi
  have hmul : e * v i = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left he.ne'

lemma select_rows [DecidableEq α] (A : γ → α → ℚ) (b : γ → ℚ) (x : α → ℝ)
    (hspan : Submodule.span ℝ {a | ∃ j, ev (fun i => (A j i : ℝ)) x = (b j : ℝ) ∧ (fun i => (A j i : ℝ)) = a} = ⊤) :
    ∃ s : α → γ,
      (Matrix.of (fun i => A (s i))).det ≠ 0 ∧
      (∀ i, ((Matrix.cramer (Matrix.of fun i => A (s i)) (b ∘ s) i / (Matrix.of fun i => A (s i)).det : ℚ) : ℝ) = x i) := by
  classical
  let B := Module.Basis.ofSpan (le_of_eq hspan.symm)
  let e := (Pi.basisFun ℝ α).indexEquiv B
  have H (i : α) : ∃ j, ev (fun k => (A j k : ℝ)) x = (b j : ℝ) ∧ (fun k => (A j k : ℝ)) = B (e i) :=
    Module.Basis.ofSpan_subset (le_of_eq hspan.symm) (show B (e i) ∈ Set.range B from ⟨e i, rfl⟩)
  choose s hs hB using H
  let Q : Matrix α α ℚ := Matrix.of (fun i => A (s i))
  let R : Matrix α α ℝ := Q.map (Rat.castHom ℝ)
  have hr (i : α) : R i = B (e i) := hB i
  have hi : ∀ v : α → ℝ, R *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hh : ev v = 0 := by
      apply B.ext
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [← hr, ev_symm]
      exact congrFun hv i
    ext i
    have heq := DFunLike.congr_fun hh (Pi.single i 1)
    simpa [ev, Pi.single_apply, mul_ite, eq_comm] using heq
  have hd : Q.det ≠ 0 := by
    intro H
    have hR : R.det = 0 := by
      change ((Rat.castHom ℝ).mapMatrix Q).det = 0
      rw [← RingHom.map_det, H, map_zero]
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hR
    exact hv (hi v hv')
  let z : α → ℚ := Q.det⁻¹ • Matrix.cramer Q (b ∘ s)
  have hz : Q *ᵥ z = b ∘ s := by
    change Q *ᵥ (Q.det⁻¹ • Matrix.cramer Q (b ∘ s)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hxz : (fun i => (z i : ℝ)) = x := by
    have hh : R *ᵥ ((fun i => (z i : ℝ)) - x) = 0 := by
      rw [Matrix.mulVec_sub]
      ext i
      change (∑ j, (A (s i) j : ℝ) * (z j : ℝ)) - ev (fun j => (A (s i) j : ℝ)) x = 0
      rw [hs]
      have he := congrFun hz i
      change (∑ j, A (s i) j * z j) = b (s i) at he
      exact sub_eq_zero.mpr (by exact_mod_cast he)
    exact sub_eq_zero.mp (hi _ hh)
  refine ⟨s, hd, fun i => ?_⟩
  convert congrFun hxz i using 2
  change Matrix.cramer Q (b ∘ s) i / Q.det = Q.det⁻¹ * _
  rw [div_eq_mul_inv, mul_comm]

def rows [DecidableEq α] (M : α → α → ℚ) : Sum α α → α → ℚ
  | .inl k, j => if j = k then 1 else 0
  | .inr k, j => M j k

def rhs : Sum α α → ℚ
  | .inl _ => 0
  | .inr _ => 1

lemma feasible [DecidableEq α] (M : α → α → ℚ) (z : α → ℝ) :
    (∀ j : Sum α α, (rhs j : ℝ) ≤ ev (fun i => (rows M j i : ℝ)) z) ↔
    (∀ i, 0 ≤ z i) ∧ (∀ j, 1 ≤ ∑ i, (M i j : ℝ) * z i) := by
  simp [Sum.forall, rhs, rows, ev, apply_ite, ite_mul]

lemma game_left (M : α → α → ℚ) (z y : α → ℝ) :
    game M z y = ∑ i, z i * (∑ j, y j * (M i j : ℝ)) := by
  simp [game, Finset.mul_sum, mul_assoc]

lemma game_right (M : α → α → ℚ) (z y : α → ℝ) :
    game M z y = ∑ j, y j * (∑ i, (M i j : ℝ) * z i) := by
  rw [game, Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma bounds_game (M : α → α → ℚ) (hs : ∀ i j, 1 ≤ M i j ∧ M i j ≤ 3)
    (x y : α → ℝ) (hx : x ∈ stdSimplex ℝ α) (hy : y ∈ stdSimplex ℝ α) :
    1 ≤ game M x y ∧ game M x y ≤ 3 := by
  have hsum (c : ℝ) : (∑ i : α, ∑ j : α, x i * y j * c) = c := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hy.2, hx.2, one_mul]
  constructor
  · rw [← hsum 1, game]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (hs i j).1) (mul_nonneg (hx.1 i) (hy.1 j))
  · rw [← hsum 3, game]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (hs i j).2) (mul_nonneg (hx.1 i) (hy.1 j))

lemma lp_slice [DecidableEq α] (M : α → α → ℚ) (x y : α → ℝ)
    (hx : x ∈ stdSimplex ℝ α) (hy : y ∈ stdSimplex ℝ α)
    (h : ∀ x' ∈ stdSimplex ℝ α, ∀ y' ∈ stdSimplex ℝ α,
      game M x' y ≤ game M x y ∧ game M x y ≤ game M x y')
    (hv : 0 < game M x y) :
    let v := game M x y
    let c := ev (fun _ : α => 1)
    let P := {z : α → ℝ | ∀ j : Sum α α, (rhs j : ℝ) ≤ ev (fun i => (rows M j i : ℝ)) z}
    (∀ z ∈ P, v⁻¹ ≤ c z) ∧
      (Set.extremePoints ℝ {z | z ∈ P ∧ c z = v⁻¹}).Nonempty := by
  dsimp only
  let v := game M x y
  let c := ev (fun _ : α => 1)
  let P := {z : α → ℝ | ∀ j : Sum α α, (rhs j : ℝ) ≤ ev (fun i => (rows M j i : ℝ)) z}
  change (∀ z ∈ P, v⁻¹ ≤ c z) ∧ (Set.extremePoints ℝ {z | z ∈ P ∧ c z = v⁻¹}).Nonempty
  have hc (z : α → ℝ) : c z = ∑ i, z i := by simp [c, ev]
  have hvx (j : α) : v ≤ ∑ i, (M i j : ℝ) * x i := by
    have he := (h x hx (Pi.single j 1) (single_mem_stdSimplex ℝ j)).2
    rw [game_right M x (Pi.single j 1)] at he
    simpa [Pi.single_apply, ite_mul, eq_comm] using he
  have hvy (i : α) : (∑ j, y j * (M i j : ℝ)) ≤ v := by
    have he := (h (Pi.single i 1) (single_mem_stdSimplex ℝ i) y hy).1
    rw [game_left M (Pi.single i 1) y] at he
    simpa [Pi.single_apply, ite_mul, eq_comm] using he
  constructor
  · intro z hz
    have hz' := (feasible M z).1 hz
    have hl : 1 ≤ game M z y := by
      rw [game_right]
      simpa [hy.2] using (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset α)) =>
        mul_le_mul_of_nonneg_left (hz'.2 j) (hy.1 j)))
    have hu : game M z y ≤ c z * v := by
      rw [game_left, hc, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hvy i) (hz'.1 i))
    have hd : 1 / v ≤ c z := (div_le_iff₀ hv).2 (hl.trans hu)
    simpa only [one_div] using hd
  · let K := {z | z ∈ P ∧ c z = v⁻¹}
    have hcl : IsClosed K := by
      have hP : P = ⋂ j : Sum α α, {z : α → ℝ | (rhs j : ℝ) ≤ ev (fun i => (rows M j i : ℝ)) z} := by
        ext z; simp [P]
      change IsClosed (P ∩ {z | c z = v⁻¹})
      refine IsClosed.inter ?_ (isClosed_eq (by dsimp [c, ev]; fun_prop) continuous_const)
      rw [hP]
      apply isClosed_iInter
      intro j
      exact isClosed_le continuous_const (by dsimp [ev]; fun_prop)
    have hcomp : IsCompact K := by
      apply (isCompact_Icc (a := (0 : α → ℝ)) (b := fun _ => v⁻¹)).of_isClosed_subset hcl
      intro z hz
      have hz' := (feasible M z).1 hz.1
      refine ⟨hz'.1, fun i => ?_⟩
      rw [← hz.2, hc]
      exact Finset.single_le_sum (fun j _ => hz'.1 j) (Finset.mem_univ i)
    apply hcomp.extremePoints_nonempty
    refine ⟨fun i => x i / v, ?_, ?_⟩
    · apply (feasible M _).2
      refine ⟨fun i => div_nonneg (hx.1 i) hv.le, fun j => ?_⟩
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      exact (le_div_iff₀ hv).2 (by simpa using hvx j)
    · rw [hc, ← Finset.sum_div, hx.2, one_div]
end

noncomputable def Q (s : ConstraintSelection N) : Matrix (PurePlan N) (PurePlan N) ℚ := by
  classical
  exact Matrix.of (fun i => rows shiftedPayoff (s i))

noncomputable def Z (s : ConstraintSelection N) (i : PurePlan N) : ℚ := by
  classical
  exact Matrix.cramer (Q s) (rhs ∘ s) i / (Q s).det

lemma sel (s : ConstraintSelection N) : selectionValue s =
    @ite ℚ ((Q s).det ≠ 0 ∧ (∀ i, 0 ≤ Z s i) ∧
      (∀ j, 1 ≤ ∑ i, shiftedPayoff i j * Z s i)) (Classical.propDecidable _)
      ((∑ i, Z s i)⁻¹) 0 := by
  classical
  have hQ : Q s = Matrix.of (fun i j => match s i with
    | .inl k => if j = k then 1 else 0
    | .inr b => shiftedPayoff j b) := by
    ext i j
    simp only [Q, Matrix.of_apply]
    cases s i <;> rfl
  have hR : (rhs ∘ s) = (fun i => match s i with | .inl _ => 0 | .inr _ => 1) := by
    funext i
    change rhs (s i) = _
    cases s i <;> rfl
  unfold selectionValue Z
  dsimp only
  simp only [hQ, hR]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma exact_spec (v : ℝ) (hv : 0 ≤ v)
    (hu : ∀ s : ConstraintSelection N, (selectionValue s : ℝ) ≤ v)
    (he : ∃ s : ConstraintSelection N, (selectionValue s : ℝ) = v) :
    (exactValue N : ℝ) = v - 2 := by
  classical
  unfold exactValue
  dsimp only
  rw [Rat.cast_sub, Rat.cast_ofNat]
  congr 1
  apply le_antisymm
  · obtain ⟨s, hs⟩ := he
    rw [← hs]
    apply Rat.cast_le.mpr
    apply Finset.max'_le
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · subst z
      exact_mod_cast (show 0 ≤ (selectionValue s : ℝ) by rw [hs]; exact hv)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact_mod_cast (show (selectionValue t : ℝ) ≤ (selectionValue s : ℝ) by rw [hs]; exact hu t)
  · obtain ⟨s, hs⟩ := he
    rw [← hs]
    apply Rat.cast_le.mpr
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, by simp, rfl⟩)

lemma cert (v : ℝ) (hv : 0 < v)
    (hmin : ∀ z : PurePlan N → ℝ, (∀ i, 0 ≤ z i) →
      (∀ j, 1 ≤ ∑ i, (shiftedPayoff i j : ℝ) * z i) → v⁻¹ ≤ ∑ i, z i)
    (s : ConstraintSelection N) : (selectionValue s : ℝ) ≤ v := by
  classical
  rw [sel]
  split_ifs with h
  · rw [Rat.cast_inv, Rat.cast_sum]
    have h' : v⁻¹ ≤ ∑ i, (Z s i : ℝ) := hmin _
      (fun i => by exact_mod_cast h.2.1 i) (fun j => by exact_mod_cast h.2.2 j)
    have hp : 0 < ∑ i, (Z s i : ℝ) := lt_of_lt_of_le (inv_pos.mpr hv) h'
    simpa only [inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr hv)).2 h'
  · simpa using hv.le

lemma cert_eq (v : ℝ) (s : ConstraintSelection N)
    (hd : by classical exact (Q s).det ≠ 0)
    (h0 : ∀ i, 0 ≤ (Z s i : ℝ))
    (h1 : ∀ j, 1 ≤ ∑ i, (shiftedPayoff i j : ℝ) * (Z s i : ℝ))
    (hv : (∑ i, (Z s i : ℝ)) = v⁻¹) : (selectionValue s : ℝ) = v := by
  classical
  rw [sel, if_pos ⟨hd, fun i => by exact_mod_cast h0 i, fun j => by exact_mod_cast h1 j⟩]
  rw [Rat.cast_inv, Rat.cast_sum, hv, inv_inv]

lemma lp_value (x y : PurePlan N → ℝ) (hx : x ∈ stdSimplex ℝ (PurePlan N))
    (hy : y ∈ stdSimplex ℝ (PurePlan N))
    (h : ∀ x' ∈ stdSimplex ℝ (PurePlan N), ∀ y' ∈ stdSimplex ℝ (PurePlan N),
      game shiftedPayoff x' y ≤ game shiftedPayoff x y ∧ game shiftedPayoff x y ≤ game shiftedPayoff x y') :
    (exactValue N : ℝ) = game shiftedPayoff x y - 2 := by
  classical
  letI : Fintype (PurePlan N ⊕ PurePlan N) := instFintypeSum (PurePlan N) (PurePlan N)
  let M := shiftedPayoff (N := N)
  let v := game M x y
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one (bounds_game M shifted_bounds x y hx hy).1
  obtain ⟨hmin, z, hz⟩ := lp_slice M x y hx hy h hv
  have hspan := active_span (fun j i => (rows M j i : ℝ)) (fun j => (rhs j : ℝ))
    (ev fun _ => 1) v⁻¹ z hmin hz
  obtain ⟨s, hd, hs⟩ := select_rows (rows M) rhs z hspan
  have hsz (i : PurePlan N) : (Z s i : ℝ) = z i := hs i
  have hfeas := (feasible M z).1 hz.1.1
  apply exact_spec v hv.le
  · apply cert v hv
    intro u h0 h1
    have hh := hmin u ((feasible M u).2 ⟨h0, h1⟩)
    simpa [ev] using hh
  · refine ⟨s, cert_eq v s hd ?_ ?_ ?_⟩
    · simpa only [hsz] using hfeas.1
    · simpa only [hsz] using hfeas.2
    · simp only [hsz]
      simpa [ev] using hz.1.2

lemma saddle_ext {A B : Type*} [Nonempty A] [Nonempty B] (F : A → B → ℝ) (v : ℝ) (a : A) (b : B)
    (ha : ∀ y, v ≤ F a y) (hb : ∀ x, F x b ≤ v)
    (h : ∀ x y, -1 ≤ F x y ∧ F x y ≤ 1) :
    (⨆ x, ⨅ y, F x y) = v ∧ (⨅ y, ⨆ x, F x y) = v := by
  have lo (x : A) : BddBelow (Set.range (F x)) := ⟨-1, by rintro _ ⟨y, rfl⟩; exact (h x y).1⟩
  have hi (y : B) : BddAbove (Set.range (fun x => F x y)) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (h x y).2⟩
  have hL (x : A) : (⨅ y, F x y) ≤ v := (ciInf_le (lo x) b).trans (hb x)
  have hU (y : B) : v ≤ ⨆ x, F x y := (ha y).trans (le_ciSup (hi y) a)
  exact ⟨le_antisymm (ciSup_le hL) ((le_ciInf ha).trans (le_ciSup ⟨v, by rintro _ ⟨x, rfl⟩; exact hL x⟩ a)),
    le_antisymm ((ciInf_le ⟨v, by rintro _ ⟨y, rfl⟩; exact hU y⟩ b).trans (ciSup_le hb)) (le_ciInf hU)⟩

end OMA.Binge

open OMA.Binge in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_514921.main := by
  intro N hN
  classical
  let M := shiftedPayoff (N := N)
  obtain ⟨x, hx, y, hy, hs⟩ := gsaddle M
  let a := beh x hx.1
  let b := beh y hy.1
  rw [lp_value x y hx hy hs]
  apply saddle_ext expectedPayoff (game M x y - 2) a b
  · intro b'
    have he := game_bridge a b' x (mix b') hx (mix_simplex b') (by
      intro w d
      rw [split_turn, mix_realizes b' w d 1]
      exact congrArg (· * _) (beh_prefix x hx.1 hx.2 w d 0 (2*N) le_rfl))
    have hh := (hs x hx (mix b') (mix_simplex b')).2
    linarith
  · intro a'
    have he := game_bridge a' b (mix a') y (mix_simplex a') hy (by
      intro w d
      rw [split_turn, mix_realizes a' w d 0]
      exact congrArg (_ * ·) (beh_prefix y hy.1 hy.2 w d 1 (2*N) le_rfl))
    have hh := (hs (mix a') (mix_simplex a') y hy).1
    linarith
  · intro a' b'
    have he := game_bridge a' b' (mix a') (mix b') (mix_simplex a') (mix_simplex b') (by
      intro w d
      rw [split_turn, mix_realizes, mix_realizes])
    have hb := bounds_game M shifted_bounds (mix a') (mix b') (mix_simplex a') (mix_simplex b')
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
