import OMAReductions.R_itp_shannon_capacity_c7_R2

-- Reduction itp-shannon-capacity-c7.R2.H2.R2 of step itp-shannon-capacity-c7.R2.H2
-- Credit: @vovakirdan
/-!
Choose a shortest code violating a proposed exponential bound, with rate
base at least k+1/4. Lengths one and two are impossible by double-counting
the slices determined by edges. The threshold is strictly below theta.

Every letter in every column of a shortest counterexample has frequency
strictly greater than 1/(4k+1), while each adjacent pair has combined
frequency strictly below 4/(4k+1). Every column is necessary for separation.
More generally, on any nonempty proper cut, a subcode which is pairwise
confusable on the deleted coordinates has strictly lower rate on those
remaining than the full code has at its original length.

It suffices to bound codes satisfying all these restrictions. The two
cases distinguish whether every single-coordinate deletion is injective
as a map of plain words (though it must destroy independence), or whether
some line parallel to a coordinate axis contains at least two words.
The reduction works at all lengths, hence also for the balanced factorial
subsequence. The strict asymptotic bounds on the two classes remain open.
-/

namespace OMA.R_itp_shannon_capacity_c7_R2_H2_R2

open SimpleGraph OMA.S_itp_shannon_capacity_c7 Finset

/-- Deleting a set of coordinates on which all pairs are confusable
preserves both size and independence. -/
lemma project {m n d : ℕ} (C A : Finset (Fin n → Fin m)) (e : Fin d ↪ Fin n)
    (ind : (strongPow (cycleGraph m) n).IsIndepSet (C : Set _)) (sub : A ⊆ C)
    (outside : ∀ x ∈ A, ∀ y ∈ A, ∀ i ∉ Set.range e,
      x i = y i ∨ (cycleGraph m).Adj (x i) (y i)) :
    ∃ B : Finset (Fin d → Fin m),
      (strongPow (cycleGraph m) d).IsIndepSet (B : Set _) ∧ B.card = A.card := by
  let f := fun x : Fin n → Fin m => x ∘ e
  have back (x) (hx : x ∈ A) (y) (hy : y ∈ A)
      (close : ∀ j, x (e j) = y (e j) ∨ (cycleGraph m).Adj (x (e j)) (y (e j))) : x = y := by
    by_contra ne
    apply ind (sub hx) (sub hy) ne
    refine ⟨ne, ?_⟩
    intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      exact close j
    exact outside x hx y hy i h
  refine ⟨A.image f, ?_, card_image_of_injOn ?_⟩
  · intro u hu v hv ne adj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ne (congrArg f (back x hx y hy adj.2))
  · intro x hx y hy eq
    exact back x hx y hy fun j => Or.inl (congrFun eq j)

lemma adjacent {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {u v : Fin m} (e : v = u + 1) : (cycleGraph m).Adj u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [cycleGraph_adj]
  exact Or.inr (by rw [e, add_sub_cancel_left])

lemma edge_slice {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    (C : Finset (Fin (n+1) → Fin m))
    (ind : (strongPow (cycleGraph m) (n+1)).IsIndepSet (C : Set _))
    (i : Fin (n+1)) (s : Fin m) :
    ∃ B : Finset (Fin n → Fin m), (strongPow (cycleGraph m) n).IsIndepSet (B:Set _) ∧
      B.card = (C.filter (fun x => x i = s)).card + (C.filter (fun x => x i = s+1)).card := by
  let A := C.filter fun x => x i = s ∨ x i = s+1
  have sep : s ≠ s+1 := (adjacent hm (u:=s) rfl).ne
  have size : A.card = (C.filter (fun x => x i = s)).card +
      (C.filter (fun x => x i = s+1)).card := by
    unfold A
    rw [filter_or, card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx hy =>
      sep ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [← size]
  apply project C A i.succAboveEmb ind (filter_subset _ _)
  intro x hx y hy j hj
  have e : j = i := by
    by_contra ne
    obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq ne
    exact hj ⟨u,hu⟩
  subst j
  rcases (mem_filter.mp hx).2 with xa | xa <;> rcases (mem_filter.mp hy).2 with ya | ya
  · exact Or.inl (xa.trans ya.symm)
  · exact Or.inr (adjacent hm (by rw [xa,ya]))
  · exact Or.inr (adjacent hm (by rw [xa,ya])).symm
  · exact Or.inl (xa.trans ya.symm)

open scoped Fin.CommRing

lemma pair_sum {m : ℕ} [NeZero m] (g : Fin m → ℝ) (u : ℝ)
    (bound : ∀ s, g s + g (s+1) ≤ u) (s : Fin m) (k : ℕ) :
    ∑ i ∈ range (2*k), g (s + (i:Fin m)) ≤ k*u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
      Nat.cast_add, Nat.cast_one, ← add_assoc s, Nat.cast_add, Nat.cast_one]
    linarith [bound (s+((2*k:ℕ):Fin m))]

lemma apart {k : ℕ} (g : Fin (2*k+1) → ℝ) (u : ℝ)
    (bound : ∀ s, g s + g (s+1) ≤ u) (s : Fin (2*k+1)) :
    ∑ t, g t ≤ g s + k*u := by
  let f := fun i : ℕ => g (s+(i:Fin (2*k+1)))
  have eq : ∑ t, g t = ∑ i ∈ range (2*k+1), f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Equiv.sum_comp (Equiv.addLeft s) g).symm.trans ?_
    apply sum_congr rfl
    intro i _
    have hi : ((i.val : ℕ) : Fin (2*k+1)) = i :=
      Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt))
    simp [f, hi]
  rw [eq, sum_range_succ']
  have e : ∀ i : ℕ, f (i+1) = g ((s+1)+(i:Fin (2*k+1))) := by
    intro i
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, add_comm (i : Fin (2*k+1)), add_assoc]
  simp_rw [e]
  rw [show f 0 = g s by simp [f], add_comm]
  exact add_le_add_right (pair_sum g u bound _ k) _

lemma edge_total {k n : ℕ} (hk : 4 ≤ k)
    (C : Finset (Fin (n+1) → Fin (2*k+1)))
    (ind : (strongPow (cycleGraph (2*k+1)) (n+1)).IsIndepSet (C : Set _))
    (i : Fin (n+1)) (M : ℕ)
    (short : ∀ D : Finset (Fin n → Fin (2*k+1)),
      (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (D : Set _) → D.card ≤ M) :
    2*C.card ≤ (2*k+1)*M := by
  let g := fun t => (C.filter (fun x => x i = t)).card
  have eq : C.card = ∑ t, g t :=
    card_eq_sum_card_fiberwise (s:=C) (f:=fun x : Fin (n+1) → Fin (2*k+1) => x i) (fun _ _ => mem_univ _)
  have tr : ∑ t, g (t+1) = ∑ t, g t := Equiv.sum_comp (Equiv.addRight (1 : Fin (2*k+1))) g
  have h : ∑ t, (g t + g (t+1)) ≤ ∑ _t : Fin (2*k+1), M := by
    refine sum_le_sum fun t _ => ?_
    obtain ⟨B,hB,e⟩ := edge_slice (by omega) C ind i t
    exact e ▸ short B hB
  rw [sum_add_distrib, tr, ← eq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

lemma length_one {k : ℕ} (hk : 4 ≤ k)
    (C : Finset (Fin 1 → Fin (2*k+1)))
    (ind : (strongPow (cycleGraph (2*k+1)) 1).IsIndepSet (C : Set _)) :
    C.card ≤ k := by
  have h := edge_total hk C ind 0 1 (by
    intro D _
    simpa using card_le_univ D)
  omega

lemma theta_lower {k : ℕ} (hk : 4 ≤ k) :
    (k:ℝ) + 1/4 < lovaszThetaOddCycle (2*k+1) := by
  let m := (2*(k:ℝ)+1)
  have kr : (4:ℝ) ≤ k := by exact_mod_cast hk
  have pm : 0 < m := by dsimp [m]; positivity
  have sq : (Real.pi / m)^2 < 10 / m^2 := by
    rw [div_pow]
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos, Real.pi_lt_d2]) (by positivity)
  have cmp : ((k:ℝ)+3/4) * (10 / m^2) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    dsimp [m]
    nlinarith
  have delta : ((k:ℝ)+3/4) * (Real.pi / m)^2 < 1 :=
    (mul_lt_mul_of_pos_left sq (by positivity : 0 < (k:ℝ)+3/4)).trans cmp
  have lower := Real.one_sub_sq_div_two_le_cos (x:=Real.pi/m)
  have pc : 0 < Real.cos (Real.pi/m) := by
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) - 4 by linarith) (sq_nonneg (Real.pi/m))]
  unfold lovaszThetaOddCycle
  push_cast
  change _ < m*Real.cos (Real.pi/m) / (1 + Real.cos (Real.pi/m))
  rw [lt_div_iff₀ (by positivity)]
  have scale := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (k:ℝ)+3/4)
  have e : m = 2*(k:ℝ)+1 := rfl
  linarith only [scale,delta,congrArg (fun x => x * Real.cos (Real.pi / m)) e]

lemma marginals {k n : ℕ} (hk : 4 ≤ k) (b : ℝ) (base : (k:ℝ)+1/4 ≤ b)
    (C : Finset (Fin (n+1) → Fin (2*k+1)))
    (ind : (strongPow (cycleGraph (2*k+1)) (n+1)).IsIndepSet (C : Set _))
    (big : b^(n+1) < (C.card:ℝ))
    (short : ∀ A : Finset (Fin n → Fin (2*k+1)),
      (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (A : Set _) → (A.card:ℝ) ≤ b^n)
    (i : Fin (n+1)) (s : Fin (2*k+1)) :
    let count := fun z => (C.filter (fun x => x i = z)).card
    C.card < (4*k+1)*count s ∧ (4*k+1)*(count s+count (s+1)) < 4*C.card := by
  let g := fun t => ((C.filter (fun x => x i = t)).card : ℝ)
  have bd (t) : g t + g (t+1) ≤ b^n := by
    obtain ⟨A,hA,e⟩ := edge_slice (by omega) C ind i t
    have := short A hA
    rw [e, Nat.cast_add] at this
    exact this
  have E : (C.card:ℝ) = ∑ t, g t := by
    have cards : C.card = ∑ t, (C.filter (fun x => x i = t)).card :=
      card_eq_sum_card_fiberwise (s:=C) (f:=fun x : Fin (n+1) → Fin (2*k+1) => x i)
        (fun _ _ => mem_univ _)
    rw [cards,Nat.cast_sum]
  have pos : 0 < b := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have factor : (4*(k:ℝ)+1)*b^n < 4*C.card := by
    rw [pow_succ] at big
    linarith only [big,mul_le_mul_of_nonneg_right base (pow_nonneg pos.le n)]
  have low : (C.card:ℝ) < (4*(k:ℝ)+1)*g s := by
    have kr : (0:ℝ)<k := by positivity
    have ub := E.trans_le (apart g _ bd s)
    linarith only [mul_le_mul_of_nonneg_left ub (show (0:ℝ) ≤ 4*k+1 by positivity),
      mul_lt_mul_of_pos_left factor kr]
  have high := (mul_le_mul_of_nonneg_left (bd s)
    (show (0:ℝ) ≤ 4*k+1 by positivity)).trans_lt factor
  unfold g at low high
  constructor
  · exact_mod_cast low
  · exact_mod_cast high

lemma slice_power {k n : ℕ} (b : ℝ) (bp : 0 < b)
    (C : Finset (Fin n → Fin (2*k+1)))
    (ind : (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (C : Set _))
    (big : b^n < (C.card:ℝ))
    (short : ∀ d < n, ∀ A : Finset (Fin d → Fin (2*k+1)),
      (strongPow (cycleGraph (2*k+1)) d).IsIndepSet (A : Set _) → (A.card:ℝ) ≤ b^d)
    (d : ℕ) (dp : 0 < d) (dn : d < n) (e : Fin d ↪ Fin n)
    (A : Finset (Fin n → Fin (2*k+1))) (sub : A ⊆ C)
    (outside : ∀ x ∈ A, ∀ y ∈ A, ∀ i ∉ Set.range e,
      x i = y i ∨ (cycleGraph (2*k+1)).Adj (x i) (y i)) :
    A.card^n < C.card^d := by
  obtain ⟨B,hB,sz⟩ := project C A e ind sub outside
  have bound := short d dn B hB
  rw [sz] at bound
  have lt := pow_lt_pow_left₀ big (by positivity) dp.ne'
  have le := pow_le_pow_left₀ (by positivity) bound n
  rw [← pow_mul, Nat.mul_comm d n, pow_mul] at le
  exact_mod_cast le.trans_lt lt

lemma length_ge_three {k n : ℕ} (hk : 4 ≤ k) (b : ℝ) (base : (k:ℝ)+1/4 ≤ b)
    (C : Finset (Fin n → Fin (2*k+1)))
    (ind : (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (C : Set _))
    (big : b^n < (C.card:ℝ)) : 3 ≤ n := by
  by_contra! h
  interval_cases n
  · have hC : C.card ≤ 1 := by simpa using card_le_univ C
    have hc : (C.card:ℝ) ≤ 1 := by exact_mod_cast hC
    simp only [pow_zero] at big; exact big.not_ge hc
  · have hC : (C.card:ℝ) ≤ k := by exact_mod_cast length_one hk C ind
    rw [pow_one] at big
    linarith
  · have e := edge_total (n:=1) hk C ind 0 k (fun A hA => length_one hk A hA)
    have hC : 2*(C.card:ℝ) ≤ (2*(k:ℝ)+1)*k := by exact_mod_cast e
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (k:ℝ)+1/4) (by linarith : 0 ≤ b) |>.mpr base]

lemma critical {k n : ℕ} (b : ℝ) (base : 1 ≤ b)
    (C : Finset (Fin n → Fin (2*k+1)))
    (big : b^n < (C.card:ℝ))
    (short : ∀ d < n, ∀ A : Finset (Fin d → Fin (2*k+1)),
      (strongPow (cycleGraph (2*k+1)) d).IsIndepSet (A : Set _) → (A.card:ℝ) ≤ b^d)
    (i : Fin n) : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      ∀ j, j ≠ i → x j = y j ∨ (cycleGraph (2*k+1)).Adj (x j) (y j) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_contra no
    let f := fun x : Fin (n+1) → Fin (2*k+1) => x ∘ i.succAbove
    have sep (x) (hx : x ∈ C) (y) (hy : y ∈ C)
        (h : ∀ j : Fin n, f x j = f y j ∨ (cycleGraph (2*k+1)).Adj (f x j) (f y j)) : x = y := by
      by_contra ne
      apply no
      refine ⟨x,hx,y,hy,ne,?_⟩
      intro j ji
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq ji
      exact h u
    have inj : Set.InjOn f (C : Set _) := fun x hx y hy e =>
      sep x hx y hy (fun j => Or.inl (congrFun e j))
    have ind : (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (C.image f : Set _) := by
      intro u hu v hv ne adj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact ne (congrArg f (sep x hx y hy adj.2))
    have le := short n (by omega) _ ind
    rw [card_image_of_injOn inj] at le
    exact big.not_ge (le.trans (pow_le_pow_right₀ base (by omega)))

/-- No puncture identifies two words. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle (2*k+1) ∧
  ∀ n : ℕ, 3 ≤ n → ∀ C : Finset (Fin n → Fin (2*k+1)),
    (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (C : Set _) →
    (∀ i : Fin n, ∀ s : Fin (2*k+1),
      let count := fun z => (C.filter (fun x => x i = z)).card
      C.card < (4*k+1)*count s ∧ (4*k+1)*(count s+count (s+1)) < 4*C.card) →
    (∀ i : Fin n, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      ∀ j, j ≠ i → x j = y j ∨ (cycleGraph (2*k+1)).Adj (x j) (y j)) →
    (∀ d : ℕ, 0 < d → d < n → ∀ e : Fin d ↪ Fin n, ∀ A ⊆ C,
      (∀ x ∈ A, ∀ y ∈ A, ∀ i ∉ Set.range e,
        x i = y i ∨ (cycleGraph (2*k+1)).Adj (x i) (y i)) →
      A.card^n < C.card^d) →
    (∀ i : Fin n, ∀ x ∈ C, ∀ y ∈ C, (∀ j, j ≠ i → x j = y j) → x = y) →
    (C.card : ℝ) ≤ b^n

/-- Some coordinate line contains two words. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle (2*k+1) ∧
  ∀ n : ℕ, 3 ≤ n → ∀ C : Finset (Fin n → Fin (2*k+1)),
    (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (C : Set _) →
    (∀ i : Fin n, ∀ s : Fin (2*k+1),
      let count := fun z => (C.filter (fun x => x i = z)).card
      C.card < (4*k+1)*count s ∧ (4*k+1)*(count s+count (s+1)) < 4*C.card) →
    (∀ i : Fin n, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
      ∀ j, j ≠ i → x j = y j ∨ (cycleGraph (2*k+1)).Adj (x j) (y j)) →
    (∀ d : ℕ, 0 < d → d < n → ∀ e : Fin d ↪ Fin n, ∀ A ⊆ C,
      (∀ x ∈ A, ∀ y ∈ A, ∀ i ∉ Set.range e,
        x i = y i ∨ (cycleGraph (2*k+1)).Adj (x i) (y i)) →
      A.card^n < C.card^d) →
    (∃ i : Fin n, ∃ x ∈ C, ∃ y ∈ C, (∀ j, j ≠ i → x j = y j) ∧ x ≠ y) →
    (C.card : ℝ) ≤ b^n

theorem all_lengths (thin : H1) (thick : H2) (k : ℕ) (hk : 4 ≤ k) :
    ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle (2*k+1) ∧
      ∀ n : ℕ, ∀ C : Finset (Fin n → Fin (2*k+1)),
      (strongPow (cycleGraph (2*k+1)) n).IsIndepSet (C : Set _) →
      (C.card:ℝ) ≤ b^n := by
  obtain ⟨b₁,h₁,t₁,a₁⟩ := thin k hk
  obtain ⟨b₂,h₂,t₂,a₂⟩ := thick k hk
  let b := max ((k:ℝ)+1/4) (max b₁ b₂)
  have base : (k:ℝ)+1/4 ≤ b := le_max_left _ _
  have one : 1 ≤ b := by linarith [show (4:ℝ) ≤ k by exact_mod_cast hk]
  refine ⟨b, zero_lt_one.trans_le one, max_lt (theta_lower hk) (max_lt t₁ t₂), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C ind
    by_contra! big
    have size := length_ge_three hk b base C ind big
    have onecol := critical b one C big ih
    have cuts := slice_power b (zero_lt_one.trans_le one) C ind big ih
    have cols : ∀ i : Fin n, ∀ s : Fin (2*k+1),
        let count := fun z => (C.filter (fun x => x i = z)).card
        C.card < (4*k+1)*count s ∧ (4*k+1)*(count s+count (s+1)) < 4*C.card := by
      cases n with
      | zero => omega
      | succ j => exact marginals hk b base C ind big (ih j (by omega))
    by_cases small : ∀ i : Fin n, ∀ x ∈ C, ∀ y ∈ C, (∀ j, j ≠ i → x j = y j) → x = y
    · have h := a₁ n size C ind cols onecol cuts small
      have le : b₁ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
      exact big.not_ge (h.trans (pow_le_pow_left₀ h₁.le le _))
    push Not at small
    have h := a₂ n size C ind cols onecol cuts small
    have le : b₂ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
    exact big.not_ge (h.trans (pow_le_pow_left₀ h₂.le le _))

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨b,hb,bt,all⟩ := all_lengths h₁ h₂ k hk
  exact ⟨b,hb,bt,fun J => ⟨J,le_rfl,fun C ind _ => all _ C ind⟩⟩

end OMA.R_itp_shannon_capacity_c7_R2_H2_R2
