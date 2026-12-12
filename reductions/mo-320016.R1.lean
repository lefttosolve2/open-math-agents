import OMAStatements.S_mo_320016

/-!
When the undirected support graph has degree two everywhere, the support
condition forces each of its two distinguished generators to have an orbit
of length at least three. Such an orbit exhausts the graph by transitivity.
Each of the two generators must therefore traverse the same spanning cycle,
in either orientation. The support conditions on their products rule out
both choices. The remaining diameter questions require at least one vertex
of degree different from two.
-/

namespace OMA.R_mo_320016_R1

open OMA.S_mo_320016 Equiv Equiv.Perm Filter

private theorem neighbors_exact {n k : ℕ} (P : Fin k → Perm n) (i : Fin k) (x : Fin n)
    (hcard : (neighbors P x).ncard = 2) (hne : P i (P i x) ≠ x) :
    neighbors P x = {P i x, (P i)⁻¹ x} := by
  have hf : P i x ≠ x := fun h => hne (by rw [h, h])
  have hb : (P i)⁻¹ x ≠ x := fun h => hf (by
    have hh := congrArg (P i) h
    simpa using hh.symm)
  have hd : P i x ≠ (P i)⁻¹ x := fun h => hne (by
    have hh := congrArg (P i) h
    simpa using hh)
  symm
  apply Set.eq_of_subset_of_ncard_le _ (by rw [hcard, Set.ncard_pair hd])
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact ⟨hf, i, Or.inl rfl⟩
  · have eq := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨hb, i, Or.inr (by simp)⟩

private theorem double_move_on_cycle {n : ℕ} {p : Perm n} {a x : Fin n}
    (ha : p (p a) ≠ a) (h : p.SameCycle a x) : p (p x) ≠ x := by
  obtain ⟨m, hm⟩ := h
  intro hx
  apply ha
  apply (p ^ m).injective
  have eq (y : Fin n) : (p ^ m) (p y) = p ((p ^ m) y) := by
    exact DFunLike.congr_fun (Commute.zpow_left (Commute.refl p) m).eq y
  rw [eq, eq, hm, hx]

private theorem spanning_cycle {n k : ℕ} (P : Fin k → Perm n)
    (trans : ∀ u v : Fin n, ∃ g ∈ Subgroup.closure (Set.range P), g u = v)
    (hcard : ∀ x, (neighbors P x).ncard = 2) {i : Fin k} {a : Fin n}
    (ha : P i (P i a) ≠ a) : ∀ x, (P i).SameCycle a x := by
  let p := P i
  let S : Subgroup (Perm n) := {
    carrier := {g | ∀ x, p.SameCycle a x ↔ p.SameCycle a (g x)}
    one_mem' := fun _ => Iff.rfl
    mul_mem' := fun {g h} hg hh x => (hh x).trans (hg (h x))
    inv_mem' := fun {g} hg x => by simpa using (hg (g⁻¹ x)).symm }
  have next (j : Fin k) (x : Fin n) (hx : p.SameCycle a x) : p.SameCycle a (P j x) := by
    by_cases h : P j x = x
    · rwa [h]
    have hm : P j x ∈ neighbors P x := ⟨h, j, Or.inl rfl⟩
    rw [neighbors_exact P i x (hcard x) (double_move_on_cycle ha hx)] at hm
    rcases Set.mem_insert_iff.mp hm with he | he
    · rw [he]
      exact sameCycle_apply_right.mpr hx
    · rw [Set.mem_singleton_iff.mp he]
      exact sameCycle_symm_apply_right.mpr hx
  have prev (j : Fin k) (x : Fin n) (hx : p.SameCycle a x) : p.SameCycle a ((P j)⁻¹ x) := by
    by_cases h : (P j)⁻¹ x = x
    · rwa [h]
    have hm : (P j)⁻¹ x ∈ neighbors P x := ⟨h, j, Or.inr (by simp)⟩
    rw [neighbors_exact P i x (hcard x) (double_move_on_cycle ha hx)] at hm
    rcases Set.mem_insert_iff.mp hm with he | he
    · rw [he]
      exact sameCycle_apply_right.mpr hx
    · rw [Set.mem_singleton_iff.mp he]
      exact sameCycle_symm_apply_right.mpr hx
  have le : Subgroup.closure (Set.range P) ≤ S := (Subgroup.closure_le (K := S)).mpr (by
    rintro _ ⟨j, rfl⟩ x
    exact ⟨next j x, fun hx => by simpa using prev j (P j x) hx⟩)
  intro x
  obtain ⟨g, hg, rfl⟩ := trans a x
  exact (le hg a).mp (SameCycle.refl p a)

private theorem support_le_twice_cycles {n : ℕ} (p : Perm n)
    (short : ∀ x, p (p x) = x) : p.support.card ≤ 2 * p.cycleFactorsFinset.card := by
  classical
  have hsupport : p.support = p.cycleFactorsFinset.biUnion (fun c => c.support) := by
    ext x
    rw [Finset.mem_biUnion]
    exact mem_support_iff_mem_support_of_mem_cycleFactorsFinset
  have hcard (c : Perm n) (hc : c ∈ p.cycleFactorsFinset) : c.support.card ≤ 2 := by
    have hcyc := (mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨a, ha⟩ := hcyc.nonempty_support
    have eq := cycle_is_cycleOf ha hc
    have hpoint : c a = p a := by rw [eq, cycleOf_apply_self]
    have hdouble : c (c a) = a := by
      rw [hpoint, eq, cycleOf_apply_apply_self, short]
    calc
      c.support.card = (swap a (c a)).support.card :=
        congrArg (fun f : Perm n => f.support.card)
          (hcyc.eq_swap_of_apply_apply_eq_self (mem_support.mp ha) hdouble)
      _ ≤ 2 := (card_support_swap (mem_support.mp ha).symm).le
  rw [hsupport]
  calc
    _ ≤ ∑ c ∈ p.cycleFactorsFinset, c.support.card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ p.cycleFactorsFinset, 2 := Finset.sum_le_sum hcard
    _ = _ := by simp [Nat.mul_comm]

private theorem orientations {n : ℕ} {a : Fin n} (p q : Perm n)
    (span : ∀ x, p.SameCycle a x) (longq : ∀ x, q (q x) ≠ x)
    (edge : ∀ x, q x = p x ∨ q x = p⁻¹ x) : q = p ∨ q = p⁻¹ := by
  have orient (r : Perm n) (hr : ∀ x, r.SameCycle a x)
      (he : ∀ x, q x = r x ∨ q x = r⁻¹ x) (h : q a = r a) : q = r := by
    have step (x : Fin n) (hx : q x = r x) : q (r x) = r (r x) := by
      refine (he (r x)).resolve_right ?_
      intro eq
      apply longq x
      rw [hx, eq]
      simp
    have all (m : ℕ) : q ((r ^ m) a) = r ((r ^ m) a) := by
      induction m with
      | zero => simpa using h
      | succ m ih =>
        simpa only [pow_succ', mul_apply] using step ((r ^ m) a) ih
    apply Equiv.ext
    intro x
    obtain ⟨m, rfl⟩ := (hr x).exists_nat_pow_eq
    exact all m
  rcases edge a with h | h
  · exact Or.inl (orient p span edge h)
  · exact Or.inr (orient p⁻¹ (fun x => sameCycle_inv.mpr (span x))
      (fun x => by simpa only [inv_inv] using (edge x).symm) h)

open scoped Classical in
/-- The support conditions contradict transitivity on an everywhere degree-two support graph. -/
theorem no_degree_two {n k B : ℕ} (P : Fin k → Perm n)
    (trans : ∀ u v : Fin n, ∃ g ∈ Subgroup.closure (Set.range P), g u = v)
    (cycles : ∀ i, (P i).cycleFactorsFinset.card ≤ B)
    (hcard : ∀ x, (neighbors P x).ncard = 2)
    {i j : Fin k} (hi : 2 * B < (P i).support.card) (hj : 2 * B < (P j).support.card)
    (prod : 0 < (P i * P j).support.card) (diff : 0 < ((P i)⁻¹ * P j).support.card) : False := by
  have long (t : Fin k) (ht : 2 * B < (P t).support.card) : ∃ a, P t (P t a) ≠ a := by
    by_contra! h
    have bound := (support_le_twice_cycles (P t) h).trans (Nat.mul_le_mul_left 2 (cycles t))
    exact (not_lt_of_ge bound) ht
  obtain ⟨a, ha⟩ := long i hi
  obtain ⟨b, hb⟩ := long j hj
  have spanI := spanning_cycle P trans hcard ha
  have spanJ := spanning_cycle P trans hcard hb
  have longJ x := double_move_on_cycle hb (spanJ x)
  have edge x : P j x = P i x ∨ P j x = (P i)⁻¹ x := by
    have hm : P j x ∈ neighbors P x :=
      ⟨fun h => longJ x (by rw [h, h]), j, Or.inl rfl⟩
    rw [neighbors_exact P i x (hcard x) (double_move_on_cycle ha (spanI x))] at hm
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  rcases orientations (P i) (P j) spanI longJ edge with h | h
  · simp [h] at diff
  · simp [h] at prod

private theorem eventually_large (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → (2 * B : ℝ) < c * n / Real.log n := by
  have he := Real.isLittleO_log_id_atTop.bound (div_pos hc (show 0 < (2 * B + 1 : ℝ) by positivity))
  obtain ⟨r, hr⟩ := eventually_atTop.mp he
  obtain ⟨m, hm⟩ := exists_nat_ge r
  refine ⟨max 2 m, le_max_left _ _, fun n hn => ?_⟩
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 m).trans hn
  have hlog := Real.log_pos (show (1 : ℝ) < n by linarith)
  have rn : r ≤ (n : ℝ) := hm.trans (by exact_mod_cast (le_max_right 2 m).trans hn)
  have hh := hr (n : ℝ) rn
  simp only [Real.norm_eq_abs, abs_of_pos hlog, id_eq,
    abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)] at hh
  have hmul := (le_div_iff₀ (show 0 < (2 * B + 1 : ℝ) by positivity)).mp
    (show Real.log n ≤ c * n / (2 * B + 1 : ℝ) from by simpa only [div_mul_eq_mul_div] using hh)
  apply (lt_div_iff₀ hlog).mpr
  nlinarith

/-- The diameter bound for two generators with at least one exceptional vertex. -/
def H1 : Prop :=
  ∀ (B E : ℕ) (c : ℝ), 0 < c → ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ P : Fin 2 → Perm n,
      (∀ u v : Fin n, ∃ g ∈ Subgroup.closure (Set.range P), g u = v) →
      (∀ i, (P i).cycleFactorsFinset.card ≤ B) →
      {u : Fin n | (neighbors P u).ncard ≠ 2}.ncard ≤ E →
      (∃ u : Fin n, (neighbors P u).ncard ≠ 2) →
      (∃ i j, largeSupport c (P i) ∧ largeSupport c (P j) ∧
        largeSupport c (P i * P j) ∧ largeSupport c ((P i)⁻¹ * P j)) →
      ∀ g ∈ Subgroup.closure (Set.range P), ∃ word : List (Fin 2),
        (word.map P).prod = g ∧ (word.length : ℝ) ≤ D * n * Real.log n

/-- The diameter bound for at least three generators with an exceptional vertex. -/
def H2 : Prop :=
  ∀ (K B E : ℕ) (c : ℝ), 0 < c → ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ (n k : ℕ), N ≤ n → 3 ≤ k → k ≤ K →
    ∀ P : Fin k → Perm n,
      (∀ u v : Fin n, ∃ g ∈ Subgroup.closure (Set.range P), g u = v) →
      (∀ i, (P i).cycleFactorsFinset.card ≤ B) →
      {u : Fin n | (neighbors P u).ncard ≠ 2}.ncard ≤ E →
      (∃ u : Fin n, (neighbors P u).ncard ≠ 2) →
      (∃ i j, largeSupport c (P i) ∧ largeSupport c (P j) ∧
        largeSupport c (P i * P j) ∧ largeSupport c ((P i)⁻¹ * P j)) →
      ∀ g ∈ Subgroup.closure (Set.range P), ∃ word : List (Fin k),
        (word.map P).prod = g ∧ (word.length : ℝ) ≤ D * n * Real.log n

theorem main : H1 → H2 → type_of% @OMA.S_mo_320016.main := by
  classical
  intro two many K B E c hc
  obtain ⟨D₁, hd₁, N₁, htwo⟩ := two B E c hc
  obtain ⟨D₂, hd₂, N₂, hmany⟩ := many K B E c hc
  obtain ⟨N₀, hn₀, size⟩ := eventually_large B hc
  refine ⟨max D₁ D₂, hd₁.trans_le (le_max_left _ _), max N₀ (max N₁ N₂), ?_⟩
  intro n k hn hk P trans cycles exceptional supports g hg
  have hn₀' := (le_max_left N₀ (max N₁ N₂)).trans hn
  have hn₁' := (le_max_left N₁ N₂).trans ((le_max_right N₀ (max N₁ N₂)).trans hn)
  have hn₂' := (le_max_right N₁ N₂).trans ((le_max_right N₀ (max N₁ N₂)).trans hn)
  have small (p : Perm n) (h : largeSupport c p) : 2 * B < p.support.card := by
    have hh := (size n hn₀').trans_le h
    exact_mod_cast hh
  obtain ⟨i, j, hi, hj, hp, hd⟩ := supports
  have pos (p : Perm n) (h : largeSupport c p) : 0 < p.support.card :=
    (Nat.zero_le _).trans_lt (small p h)
  have distinct : i ≠ j := by
    intro eq
    subst j
    simpa using pos _ hd
  have k2 : 2 ≤ k := by
    have hh : 1 < Fintype.card (Fin k) :=
      Fintype.one_lt_card_iff_nontrivial.mpr (nontrivial_of_ne i j distinct)
    rw [Fintype.card_fin] at hh
    omega
  have ex : ∃ u : Fin n, (neighbors P u).ncard ≠ 2 := by
    by_contra! h
    exact no_degree_two P trans cycles h (small _ hi) (small _ hj) (pos _ hp) (pos _ hd)
  have npos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have logpos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  by_cases eq : k = 2
  · subst k
    obtain ⟨w, hw, hl⟩ := htwo n hn₁' P trans cycles exceptional ex ⟨i, j, hi, hj, hp, hd⟩ g hg
    exact ⟨w, hw, hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) npos) logpos)⟩
  · obtain ⟨w, hw, hl⟩ := hmany n k hn₂' (by omega) hk P trans cycles exceptional ex
      ⟨i, j, hi, hj, hp, hd⟩ g hg
    exact ⟨w, hw, hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) npos) logpos)⟩

end OMA.R_mo_320016_R1
