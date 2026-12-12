import OMAStatements.S_mo_262958
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Exact demand prefixes for transportation

Source: Tom Solberg, https://mathoverflow.net/questions/262958.
The method is different from the delayed column generation suggested by
Robert Israel there. All lists are fixed before solving a restricted LP.
It does not pool destinations or require a feasible restricted warm start.

Give each unit sent away from its home a secondary cost of one plus the
destination index. Improving directions are composable. Hence the directed
graph of reallocations of a lexicographic minimum is acyclic, and the cut
of strict successors bounds each home's exports. A two-column exchange
then proves the prefix rule, even when main costs tie.
-/

open Finset OMA.S_mo_262958

namespace DemandPrefix

section

variable {m n : ℕ} {c x w : Table m n} {s : Fin m → ℝ} {d : Fin n → ℝ}
  {b : Fin n → Fin m}

lemma col_bound (h : feasible s d x) (i : Fin m) (j : Fin n) : x i j ≤ d j := by
  rw [← h.2.2 j]
  exact single_le_sum (f := fun r => x r j) (fun r _ => h.1 r j) (mem_univ i)

lemma populated (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (bal : ∑ i, s i = ∑ j, d j) : ∃ x, feasible s d x := by
  have ht : 0 ≤ ∑ j, d j := sum_nonneg fun j _ => hd j
  rcases ht.eq_or_lt with hz | hp
  · have sd := (sum_eq_zero_iff_of_nonneg (s := univ) (f := d) (fun j _ => hd j)).mp hz.symm
    have ss := (sum_eq_zero_iff_of_nonneg (s := univ) (f := s)
      (fun i _ => hs i)).mp (bal.trans hz.symm)
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun i => by simp [ss i (mem_univ i)],
      fun j => by simp [sd j (mem_univ j)]⟩
  refine ⟨fun i j => s i * d j * (∑ k, d k)⁻¹,
    fun i j => mul_nonneg (mul_nonneg (hs i) (hd j)) (inv_nonneg.mpr ht), ?_, ?_⟩
  · intro i
    rw [← sum_mul, ← mul_sum, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  · intro j
    rw [← sum_mul, ← sum_mul, bal, mul_comm _ (d j), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

lemma compact_region (s : Fin m → ℝ) (d : Fin n → ℝ) :
    IsCompact {x | feasible s d x} := by
  let U : Table m n := fun _ j => d j
  have e : {x | feasible s d x} =
      Set.Icc (0 : Table m n) U ∩
        ({x : Table m n | ∀ i, ∑ j, x i j = s i} ∩
         {x : Table m n | ∀ j, ∑ i, x i j = d j}) := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, col_bound h⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e]
  apply isCompact_Icc.inter_right
  have ev (i : Fin m) (j : Fin n) : Continuous (fun x : Table m n => x i j) :=
    (continuous_apply j).comp (continuous_apply i)
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun j _ => ev i j) continuous_const
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq
      (continuous_finsetSum _ fun i _ => ev i j) continuous_const

lemma cont_cost (c : Table m n) : Continuous (cost c) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

def best (s : Fin m → ℝ) (d : Fin n → ℝ) (c w x : Table m n) : Prop :=
  feasible s d x ∧ ∀ y, feasible s d y →
    cost c x ≤ cost c y ∧ (cost c y ≤ cost c x → cost w x ≤ cost w y)

lemma best_exists (c w : Table m n) (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j)
    (bal : ∑ i, s i = ∑ j, d j) : ∃ x, best s d c w x := by
  have K := compact_region s d
  obtain ⟨a, ha, ma⟩ := K.exists_isMinOn (populated hs hd bal) (cont_cost c).continuousOn
  have K' := K.inter_right (isClosed_le (cont_cost c) (continuous_const (y := cost c a)))
  obtain ⟨x, ⟨hx, hxa⟩, mx⟩ := K'.exists_isMinOn ⟨a, ha, le_refl (cost c a)⟩ (cont_cost w).continuousOn
  exact ⟨x, hx, fun y hy => ⟨le_trans hxa (ma hy), fun h => mx ⟨hy, le_trans h hxa⟩⟩⟩

end

section

variable {m n : ℕ} {c x w z z' : Table m n} {s : Fin m → ℝ} {d : Fin n → ℝ}
  {a r t : Fin m}

def shift (x : Table m n) (a r : Fin m) (z : Table m n) : Prop :=
  (∃ M : ℝ, 0 < M ∧ ∀ i j, 0 ≤ M * x i j + z i j) ∧
  (∀ i, ∑ j, z i j = (if i = a then 1 else 0) - (if i = r then 1 else 0)) ∧
  (∀ j, ∑ i, z i j = 0)

lemma join_shift (h : shift x a r z) (k : shift x r t z') : shift x a t (z + z') := by
  obtain ⟨M, hm, hM⟩ := h.1
  obtain ⟨N, hn, hN⟩ := k.1
  refine ⟨⟨M+N, add_pos hm hn, fun i j => ?_⟩, fun i => ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, add_mul]
    linarith only [hM i j, hN i j]
  · simp only [Pi.add_apply, sum_add_distrib, h.2.1 i, k.2.1 i]
    ring
  · simp only [Pi.add_apply, sum_add_distrib, h.2.2 j, k.2.2 j, add_zero]

lemma add_cost (c z z' : Table m n) : cost c (z + z') = cost c z + cost c z' := by
  simp only [cost, Pi.add_apply, mul_add, sum_add_distrib]

lemma scale_cost (c x z : Table m n) (M : ℝ) :
    cost c (fun i j => (M * x i j + z i j) * M⁻¹) =
      (M * cost c x + cost c z) * M⁻¹ := by
  unfold cost
  simp only [mul_sum, ← sum_add_distrib, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma closed_shift (h : best s d c w x) (hz : shift x a a z)
    (hc : cost c z ≤ 0) : 0 ≤ cost w z := by
  obtain ⟨M, hm, hM⟩ := hz.1
  let y : Table m n := fun i j => (M * x i j + z i j) * M⁻¹
  have hy : feasible s d y := by
    refine ⟨fun i j => mul_nonneg (hM i j) (inv_pos.mpr hm).le, fun i => ?_, fun j => ?_⟩
    · unfold y
      rw [← sum_mul, sum_add_distrib, ← mul_sum, h.1.2.1 i, hz.2.1 i, sub_self,
        add_zero, mul_comm M, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
    · unfold y
      rw [← sum_mul, sum_add_distrib, ← mul_sum, h.1.2.2 j, hz.2.2 j,
        add_zero, mul_comm M, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
  have diff (v : Table m n) : cost v y = cost v x + cost v z * M⁻¹ := by
    unfold y
    rw [scale_cost, add_mul, mul_comm M, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one]
  have hyc : cost c y ≤ cost c x := by
    rw [diff]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hc (inv_pos.mpr hm).le)
  have hyw := (h.2 y hy).2 hyc
  rw [diff] at hyw
  exact nonneg_of_mul_nonneg_left (show 0 ≤ cost w z * M⁻¹ by linarith only [hyw]) (inv_pos.mpr hm)

noncomputable def unitMove (a r : Fin m) (j : Fin n) : Table m n :=
  fun i k => if k = j then (if i = a then 1 else 0) - (if i = r then 1 else 0) else 0

lemma unit_cost (c : Table m n) (a r : Fin m) (j : Fin n) :
    cost c (unitMove a r j) = c a j - c r j := by
  simp [cost, unitMove, mul_ite, mul_sub, sum_sub_distrib]

lemma step_shift (h : feasible s d x) (a : Fin m) {j : Fin n} (pos : 0 < x r j) :
    shift x a r (unitMove a r j) := by
  refine ⟨⟨(x r j)⁻¹, inv_pos.mpr pos, fun i k => ?_⟩, ?_, ?_⟩
  · have hh := mul_nonneg (inv_pos.mpr pos).le (h.1 i k)
    by_cases kk : k = j
    · subst k
      by_cases hi : i = r
      · subst i
        simp only [unitMove, ↓reduceIte, inv_mul_cancel₀ pos.ne']
        split <;> norm_num
      · simp only [unitMove, ↓reduceIte, if_neg hi]
        split <;> linarith only [hh]
    · simpa [unitMove, kk] using hh
  · intro i
    simp [unitMove]
  · intro k
    by_cases hh : k = j <;> simp [unitMove, hh, sum_sub_distrib]

end

section

variable {m n : ℕ} {c x : Table m n} {s p : Fin m → ℝ} {d : Fin n → ℝ}
  {b : Fin n → Fin m} {a r t : Fin m}

noncomputable def penalty (b : Fin n → Fin m) : Table m n :=
  fun i j => if i = b j then 0 else (j.val : ℝ) + 1

/-- An improving rerouting, measured relative to the row prices. -/
def reaches (x c : Table m n) (b : Fin n → Fin m) (p : Fin m → ℝ) (a r : Fin m) : Prop :=
  ∃ z, shift x a r z ∧ cost c z ≤ p a - p r ∧ cost (penalty b) z < 0

lemma chain (h : reaches x c b p a r) (k : reaches x c b p r t) :
    reaches x c b p a t := by
  obtain ⟨u, hu, cu, wu⟩ := h
  obtain ⟨v, hv, cv, wv⟩ := k
  refine ⟨u+v, join_shift hu hv, ?_, ?_⟩
  · rw [add_cost]
    linarith only [cu, cv]
  · rw [add_cost]
    exact add_neg wu wv

lemma no_return (h : best s d c (penalty b) x) (a : Fin m) :
    ¬ reaches x c b p a a := by
  rintro ⟨z, hz, hc, hw⟩
  rw [sub_self] at hc
  exact hw.not_ge (closed_shift h hz hc)

lemma edge (h : feasible s d x)
    (home : ∀ j r, c (b j) j - p (b j) ≤ c r j - p r)
    {j : Fin n} (hr : r ≠ b j) (pos : 0 < x r j) : reaches x c b p (b j) r := by
  refine ⟨_, step_shift h (b j) pos, ?_, ?_⟩
  · rw [unit_cost]
    linarith only [home j r]
  · rw [unit_cost]
    simp only [penalty, ↓reduceIte, if_neg hr]
    linarith only [Nat.cast_nonneg (α := ℝ) j.val]

noncomputable def sent (x : Table m n) (d : Fin n → ℝ) (b : Fin n → Fin m)
    (a : Fin m) (j : Fin n) : ℝ := if b j = a then d j - x a j else 0

lemma sent_nonneg (h : feasible s d x) (b : Fin n → Fin m) (a : Fin m) (j : Fin n) :
    0 ≤ sent x d b a j := by
  unfold sent
  split
  · exact sub_nonneg.mpr (col_bound h a j)
  · exact le_rfl

lemma sent_pos (h : feasible s d x) {j : Fin n} (hr : r ≠ b j) (pos : 0 < x r j) :
    0 < sent x d b (b j) j := by
  have z := single_le_sum (f := fun i => x i j) (fun i _ => h.1 i j)
    (show r ∈ univ.erase (b j) from mem_erase.mpr ⟨hr, mem_univ _⟩)
  have k := sum_erase_add univ (fun i => x i j) (mem_univ (b j))
  rw [h.2.2 j] at k
  rw [sent, if_pos rfl]
  linarith only [pos, z, k]

/-- A cut of the short side. The strict successors of a receive everything
    exported by a and also serve all demand that was initially theirs. -/
lemma export_bound (h : best s d c (penalty b) x)
    (home : ∀ j r, c (b j) j - p (b j) ≤ c r j - p r) (a : Fin m) :
    ∑ j, sent x d b a j ≤ excess s d b := by
  classical
  let D := univ.filter (reaches x c b p a)
  have mem (r : Fin m) : r ∈ D ↔ reaches x c b p a r := by simp [D]
  have ha : a ∉ D := fun hmem => no_return h a ((mem a).mp hmem)
  have cut (j : Fin n) :
      sent x d b a j + (∑ i ∈ D, if b j = i then d j else 0) ≤ ∑ i ∈ D, x i j := by
    rw [sum_ite_eq]
    by_cases H : b j = a
    · have sub : ∑ i ∈ univ.erase a, x i j ≤ ∑ i ∈ D, x i j := by
        have e : ∑ i ∈ univ.erase a, x i j = ∑ i ∈ D, x i j := by
          symm
          apply sum_subset
          · exact fun i hi => mem_erase.mpr ⟨fun eq => ha (eq ▸ hi), mem_univ _⟩
          · intro i hi hn
            have ne := (mem_erase.mp hi).1
            by_contra nz
            have rr := edge h.1 home (show i ≠ b j by rwa [H]) (lt_of_le_of_ne
              (h.1.1 i j) (Ne.symm nz))
            rw [H] at rr
            exact hn ((mem i).mpr rr)
        exact e.le
      have e := sum_erase_add univ (fun i => x i j) (mem_univ a)
      rw [h.1.2.2 j] at e
      simp only [sent, H, ↓reduceIte, if_neg ha, add_zero]
      linarith only [e, sub]
    · rw [sent, if_neg H, zero_add]
      by_cases hb : b j ∈ D
      · rw [if_pos hb, ← h.1.2.2 j]
        apply le_of_eq
        symm
        apply sum_subset (subset_univ D)
        intro i _ hn
        by_contra nz
        have hi : i ≠ b j := fun eq => hn (eq.symm ▸ hb)
        exact hn ((mem i).mpr (chain ((mem _).mp hb)
          (edge h.1 home hi (lt_of_le_of_ne (h.1.1 i j) (Ne.symm nz)))))
      · rw [if_neg hb]
        exact sum_nonneg fun i _ => h.1.1 i j
  have total := sum_le_sum (s := univ) (fun j _ => cut j)
  rw [sum_add_distrib, sum_comm (s := univ) (t := D), sum_comm (s := univ) (t := D)] at total
  simp only [h.1.2.1] at total
  calc
    _ ≤ ∑ i ∈ D, (s i - load d b i) := by
      rw [sum_sub_distrib]
      exact le_sub_iff_add_le.mpr total
    _ ≤ ∑ i ∈ D, max (s i - load d b i) 0 := sum_le_sum fun i _ => le_max_left _ _
    _ ≤ excess s d b := sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun _ _ _ => le_max_right _ _)

end

section

variable {m n : ℕ} {c x : Table m n} {s p : Fin m → ℝ} {d : Fin n → ℝ}
  {b : Fin n → Fin m} {r : Fin m} {j k : Fin n}

/-- If j uses a non-home row, every earlier destination from the same home
    on that row's list has already given up all service by its home. -/
lemma exhausted (h : best s d c (penalty b) x) (hr : r ≠ b j) (pos : 0 < x r j)
    (hk : b k = b j) (ord : earlier c (b j) r k j) : x (b j) k = 0 := by
  by_contra nz
  have hkpos := lt_of_le_of_ne (h.1.1 (b j) k) (Ne.symm nz)
  have sw := join_shift (step_shift h.1 (b j) pos) (step_shift h.1 r hkpos)
  have swapCost : cost c (unitMove (b j) r j + unitMove r (b j) k) =
      (c r k - c (b j) k) - (c r j - c (b j) j) := by
    rw [add_cost, unit_cost, unit_cost]
    ring
  rcases ord with cheap | ⟨tie, lt⟩
  · have negative := show cost c (unitMove (b j) r j + unitMove r (b j) k) < 0 by
      rw [swapCost]
      exact sub_neg.mpr cheap
    have primary : best s d c c x := ⟨h.1, fun y hy => ⟨(h.2 y hy).1, fun _ => (h.2 y hy).1⟩⟩
    exact negative.not_ge (closed_shift primary sw negative.le)
  · have z := closed_shift h sw (by rw [swapCost, tie, sub_self])
    rw [add_cost, unit_cost, unit_cost] at z
    simp only [penalty, hk, ↓reduceIte, if_neg hr] at z
    have kl : (k.val : ℝ) < j.val := Nat.cast_lt.mpr lt
    linarith only [z, kl]

lemma kept (h : best s d c (penalty b) x)
    (home : ∀ j r, c (b j) j - p (b j) ≤ c r j - p r) : restricted c s d b x := by
  classical
  refine ⟨h.1, fun r j pos => ?_⟩
  by_cases hr : r = b j
  · exact Or.inl hr
  right
  refine mem_filter.mpr ⟨mem_univ _, rfl, lt_of_lt_of_le pos (col_bound h.1 r j), ?_⟩
  let F := before c d b (b j) r j
  have eq : ∑ k ∈ F, d k = ∑ k ∈ F, sent x d b (b j) k := by
    apply sum_congr rfl
    intro k hmem
    have hkb : b k = b j ∧ 0 < d k ∧ earlier c (b j) r k j := (mem_filter.mp hmem).2
    rw [sent, if_pos hkb.1, exhausted h hr pos hkb.1 hkb.2.2, sub_zero]
  have out : j ∉ F := by
    intro hj
    have z : earlier c (b j) r j j := (mem_filter.mp hj).2.2.2
    simp [earlier] at z
  have sub := sum_le_sum_of_subset_of_nonneg (f := sent x d b (b j))
    (show F ⊆ univ.erase j from fun k hk =>
      mem_erase.mpr ⟨fun e => out (e ▸ hk), mem_univ _⟩)
    (fun k _ _ => sent_nonneg h.1 b (b j) k)
  have e := sum_erase_add univ (sent x d b (b j)) (mem_univ j)
  have sp := sent_pos h.1 hr pos
  apply lt_of_lt_of_le _ (export_bound h home (b j))
  change (∑ k ∈ F, d k) < _
  rw [eq]
  linarith only [sub, sp, e]

end

section

variable {m n : ℕ} {c : Table m n} {s : Fin m → ℝ} {d : Fin n → ℝ}
  {b : Fin n → Fin m}

lemma list_bound (c : Table m n) (i r : Fin m) {δ : ℝ} {K : ℕ} (hδ : 0 < δ)
    (minD : ∀ j, 0 < d j → δ ≤ d j) (budget : excess s d b ≤ K * δ) :
    (shortlist c s d b i r).card ≤ K := by
  classical
  let L := shortlist c s d b i r
  let key := fun j => c r j - c i j
  by_contra! large
  obtain ⟨u, hu, top⟩ := exists_max_image L key (card_pos.mp (lt_of_le_of_lt (Nat.zero_le K) large))
  let T := L.filter fun j => key j = key u
  obtain ⟨j, hj, last⟩ := exists_max_image T id ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨jL, ju⟩ := mem_filter.mp hj
  have sub : L.erase j ⊆ before c d b i r j := by
    intro k hk
    obtain ⟨kn, kL⟩ := mem_erase.mp hk
    obtain ⟨kb, kp, _⟩ := (mem_filter.mp kL).2
    refine mem_filter.mpr ⟨mem_univ _, kb, kp, ?_⟩
    have le : key k ≤ key j := (top k kL).trans_eq ju.symm
    rcases le.eq_or_lt with eq | lt
    · exact Or.inr ⟨eq, lt_of_le_of_ne (last k (mem_filter.mpr ⟨kL, eq.trans ju⟩)) kn⟩
    · exact Or.inl lt
  have bound : K ≤ (L.erase j).card := by
    rw [card_erase_of_mem jL]
    change K < L.card at large
    omega
  apply (not_le_of_gt (mem_filter.mp jL).2.2.2)
  calc
    excess s d b ≤ (K : ℝ) * δ := budget
    _ ≤ ((L.erase j).card : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) hδ.le
    _ = ∑ _k ∈ L.erase j, δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ L.erase j, d k := sum_le_sum fun k hk =>
      minD k (mem_filter.mp (mem_erase.mp hk).2).2.2.1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun k hk _ =>
      le_of_lt (mem_filter.mp hk).2.2.1

lemma count (c : Table m n) {δ : ℝ} {K : ℕ} (hδ : 0 < δ)
    (minD : ∀ j, 0 < d j → δ ≤ d j) (budget : excess s d b ≤ K * δ) :
    extras c s d b ≤ m * (m - 1) * K := by
  unfold extras
  calc
    _ ≤ ∑ i : Fin m, ∑ _r ∈ univ.erase i, K :=
      sum_le_sum fun i _ => sum_le_sum fun r _ => list_bound c i r hδ minD budget
    _ = _ := by simp [card_erase_of_mem, mul_assoc]

end

end DemandPrefix

theorem OMA.solution : type_of% @OMA.S_mo_262958.main := by
  intro m n c s d hs hd bal p b home
  obtain ⟨x, hx⟩ := DemandPrefix.best_exists c (DemandPrefix.penalty b) hs hd bal
  exact ⟨⟨x, DemandPrefix.kept hx home, fun y hy => (hx.2 y hy).1⟩,
    fun _ _ hδ minD budget => DemandPrefix.count c hδ minD budget⟩
