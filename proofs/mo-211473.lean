import OMAStatements.S_mo_211473
import Mathlib

open OMA.S_mo_211473
open scoped BigOperators

namespace OMA.Mo211473

private abbrev Word (N : ℕ) := Fin (2 * N) → Bool

private noncomputable def event {N : ℕ} (P : Word N → Prop) : Finset (Word N) := by
  classical
  exact Finset.univ.filter P

private lemma mem_event {N : ℕ} {P : Word N → Prop} {w : Word N} : w ∈ event P ↔ P w := by
  simp [event]

private noncomputable def prob (N : ℕ) (P : Word N → Prop) : ℝ :=
  ((event P).card : ℝ) / 4 ^ N

private lemma prob_nonneg (N : ℕ) (P : Word N → Prop) : 0 ≤ prob N P := by
  unfold prob
  positivity

private lemma prob_congr {N : ℕ} {P Q : Word N → Prop} (h : ∀ w, P w ↔ Q w) :
    prob N P = prob N Q := by
  congr 1
  exact funext fun w => propext (h w)

private lemma prob_true (N : ℕ) : prob N (fun _ => True) = 1 := by
  classical
  have h : event (N := N) (fun _ => True) = Finset.univ := by ext; simp [mem_event]
  simp [prob, h, pow_mul]

private lemma prob_partition {N : ℕ} {ι : Type*} (S : Finset ι) (P : ι → Word N → Prop)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ w, P i w → P j w → i = j) :
    prob N (fun w => ∃ i ∈ S, P i w) = ∑ i ∈ S, prob N (P i) := by
  classical
  have he : event (fun w => ∃ i ∈ S, P i w) = S.biUnion (fun i => event (P i)) := by
    ext w
    simp [mem_event]
  have hd : (↑S : Set ι).PairwiseDisjoint (fun i => event (P i)) := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun w hwi hwj =>
      hij (h i hi j hj w (mem_event.mp hwi) (mem_event.mp hwj))
  unfold prob
  rw [he, Finset.card_biUnion hd, Nat.cast_sum, Finset.sum_div]

private def splitIndex {N a : ℕ} (h : a ≤ N) : Fin (2 * a) ⊕ Fin (2 * (N - a)) ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def split {N a : ℕ} (h : a ≤ N) : Word N ≃ Word a × Word (N - a) :=
  (Equiv.arrowCongr (splitIndex h).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private lemma splitIndex_right {N a : ℕ} (h : a ≤ N) (i : Fin (2 * (N - a))) :
    (splitIndex h (Sum.inr i)).val = 2 * a + i.val := by
  simp [splitIndex, finSumFinEquiv_apply_right]

private lemma prob_split {N a : ℕ} (h : a ≤ N) (P : Word a → Prop) (Q : Word (N - a) → Prop) :
    prob N (fun w => P (split h w).1 ∧ Q (split h w).2) = prob a P * prob (N - a) Q := by
  classical
  let e : {w : Word N // P (split h w).1 ∧ Q (split h w).2} ≃
      {u : Word a // P u} × {v : Word (N - a) // Q v} :=
    ((split h).subtypeEquivOfSubtype (p := fun z => P z.1 ∧ Q z.2)).trans
      Equiv.subtypeProdEquivProd
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  have card_event {M : ℕ} (R : Word M → Prop) [Fintype {w // R w}] :
      Fintype.card {w // R w} = (event R).card :=
    Fintype.card_of_subtype _ fun _ => mem_event
  simp only [card_event] at hc
  unfold prob
  rw [hc, Nat.cast_mul, ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le h]

private def ones {N : ℕ} (w : Word N) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * N) => i.val < 2 * s ∧ w i = true).card

private lemma ones_sum {N : ℕ} (w : Word N) (s : ℕ) :
    ones w s = ∑ i : Fin (2 * N), if i.val < 2 * s ∧ w i = true then 1 else 0 := by
  rw [ones, Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma ones_split {N a : ℕ} (h : a ≤ N) (w : Word N) (s : ℕ) :
    ones w s = ones (split h w).1 s + ones (split h w).2 (s - a) := by
  simp only [ones_sum]
  rw [← (splitIndex h).sum_comp, Fintype.sum_sum_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [splitIndex_right]
  change (if 2 * a + i.val < 2 * s ∧ w (splitIndex h (Sum.inr i)) = true then 1 else 0) =
      (if i.val < 2 * (s - a) ∧ w (splitIndex h (Sum.inr i)) = true then 1 else 0)
  have hi : (2 * a + i.val < 2 * s) ↔ i.val < 2 * (s - a) := by omega
  simp only [hi]

private lemma ones_zero {N : ℕ} (w : Word N) : ones w 0 = 0 := by
  simp [ones_sum]

private lemma ones_full {N : ℕ} (w : Word N) {s : ℕ} (h : N ≤ s) :
    ones w s = (Finset.univ.filter fun i => w i = true).card := by
  unfold ones
  congr 1
  ext i
  have hi := i.isLt
  simp [show i.val < 2 * s by omega]

private lemma balanced_zero {N : ℕ} (w : Word N) : BalancedAt w 0 := ones_zero w

private lemma balanced_early {N a s : ℕ} (h : a ≤ N) (hs : s ≤ a) (w : Word N) :
    BalancedAt w s ↔ BalancedAt (split h w).1 s := by
  change ones w s = s ↔ ones (split h w).1 s = s
  rw [ones_split h, Nat.sub_eq_zero_of_le hs, ones_zero, Nat.add_zero]

private lemma balanced_late {N a s : ℕ} (h : a ≤ N) (hs : a ≤ s) {w : Word N}
    (hw : BalancedAt w a) : BalancedAt w s ↔ BalancedAt (split h w).2 (s - a) := by
  have hw' : ones (split h w).1 a = a := (balanced_early h le_rfl w).mp hw
  change ones w s = s ↔ ones (split h w).2 (s - a) = s - a
  rw [ones_split h, ones_full _ hs, ← ones_full _ le_rfl, hw']
  omega

private noncomputable def returnProb (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

private lemma returnProb_antitone : Antitone returnProb := by
  apply antitone_nat_of_succ_le
  intro n
  have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h' : ((n + 1).centralBinom : ℝ) / 4 ≤ (n.centralBinom : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ) + 1)
    rw [h]
    nlinarith only [show (0 : ℝ) ≤ n.centralBinom by positivity]
  calc
    returnProb (n + 1) = ((n + 1).centralBinom : ℝ) / 4 / 4 ^ n := by
      rw [returnProb, pow_succ, div_div, mul_comm (4 : ℝ)]
    _ ≤ returnProb n := div_le_div_of_nonneg_right h' (by positivity)

private lemma prob_balanced_full (n : ℕ) : prob n (fun w => BalancedAt w n) = returnProb n := by
  classical
  let support (w : Word n) : Finset (Fin (2 * n)) := Finset.univ.filter fun i => w i = true
  have hb (w : Word n) : BalancedAt w n ↔ (support w).card = n := by
    change ones w n = n ↔ (support w).card = n
    rw [ones_full w le_rfl]
  have hc : (event (fun w => BalancedAt (N := n) w n)).card =
      ((Finset.univ : Finset (Fin (2 * n))).powersetCard n).card := by
    apply Finset.card_bij (fun w _ => support w)
    · intro w hw
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hb w).mp (mem_event.mp hw)⟩
    · intro w₁ _ w₂ _ h
      funext i
      have hm := Finset.ext_iff.mp h i
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      cases h₁ : w₁ i <;> cases h₂ : w₂ i <;> simp_all
    · intro S hS
      let w : Word n := fun i => decide (i ∈ S)
      have hw : support w = S := by
        ext i
        simp [support, w]
      exact ⟨w, mem_event.mpr ((hb w).mpr (hw.symm ▸ (Finset.mem_powersetCard.mp hS).2)), hw⟩
  simp [prob, returnProb, hc, Finset.card_powersetCard, Nat.centralBinom, two_mul]

private lemma prob_prefix {N a : ℕ} (h : a ≤ N) (P : Word a → Prop) :
    prob N (fun w => P (split h w).1) = prob a P := by
  calc
    _ = prob N (fun w => P (split h w).1 ∧ True) := prob_congr fun _ => by simp
    _ = _ := by rw [prob_split h P (fun _ => True), prob_true, mul_one]

private lemma prob_balanced {N s : ℕ} (hs : s ≤ N) :
    prob N (fun w => BalancedAt w s) = returnProb s := by
  calc
    _ = prob N (fun w => BalancedAt (split hs w).1 s) := prob_congr (balanced_early hs le_rfl)
    _ = prob s (fun w => BalancedAt w s) := prob_prefix hs (fun w => BalancedAt w s)
    _ = _ := prob_balanced_full s

private def avoids {N : ℕ} (w : Word N) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ N → ¬ BalancedAt w r

private noncomputable def noReturn (n : ℕ) : ℝ := prob n avoids

private def last (m r : ℕ) (w : Word m) : Prop :=
  BalancedAt w r ∧ ∀ u : ℕ, r < u → u ≤ m → ¬ BalancedAt w u

private lemma prob_last {m r : ℕ} (hr : r ≤ m) :
    prob m (last m r) = returnProb r * noReturn (m - r) := by
  calc
    _ = prob m (fun w => BalancedAt (split hr w).1 r ∧ avoids (split hr w).2) := by
      apply prob_congr
      intro w
      have he := balanced_early hr le_rfl w
      constructor
      · rintro ⟨hw, hno⟩
        refine ⟨he.mp hw, fun u hu hum hb => hno (r + u) (by omega) (by omega) ?_⟩
        apply (balanced_late hr (Nat.le_add_right r u) hw).mpr
        simpa using hb
      · rintro ⟨hw, hno⟩
        refine ⟨he.mpr hw, fun u hu hum hb => hno (u - r) (by omega) (by omega) ?_⟩
        exact (balanced_late hr hu.le (he.mpr hw)).mp hb
    _ = _ := by
      rw [prob_split hr (fun w => BalancedAt w r) avoids, prob_balanced_full, noReturn]

/-- The last balanced prefix, with time zero allowed, partitions all words. -/
private lemma return_convolution (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), returnProb r * noReturn (m - r) = 1 := by
  classical
  calc
    _ = ∑ r ∈ Finset.range (m + 1), prob m (last m r) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact (prob_last (by simpa using hr)).symm
    _ = prob m (fun w => ∃ r ∈ Finset.range (m + 1), last m r w) := by
      symm
      apply prob_partition
      intro r hrange u hurange w hr hu
      have hrm : r ≤ m := by simpa using hrange
      have hum : u ≤ m := by simpa using hurange
      exact le_antisymm (le_of_not_gt fun h => hu.2 r h hrm hr.1)
        (le_of_not_gt fun h => hr.2 u h hum hu.1)
    _ = prob m (fun _ => True) := by
      apply prob_congr
      intro w
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      let S := (Finset.range (m + 1)).filter (BalancedAt w)
      have hn : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, balanced_zero w⟩⟩
      have hm := Finset.mem_filter.mp (S.max'_mem hn)
      refine ⟨S.max' hn, hm.1, hm.2, fun u hu hum hb => (not_le_of_gt hu) ?_⟩
      exact S.le_max' u (Finset.mem_filter.mpr ⟨by simpa using hum, hb⟩)
    _ = 1 := prob_true m

private def first {N k : ℕ} (s : Fin k → ℕ) (i : Fin k) (w : Word N) : Prop :=
  BalancedAt w (s i) ∧ ∀ l < i, ¬ BalancedAt w (s l)

private lemma first_unique {N k : ℕ} {s : Fin k → ℕ} {i j : Fin k} {w : Word N}
    (hi : first s i w) (hj : first s j w) : i = j :=
  le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1) (le_of_not_gt fun h => hj.2 i h hi.1)

private lemma exists_first_le {N k : ℕ} (s : Fin k → ℕ) (w : Word N) (j : Fin k)
    (hj : BalancedAt w (s j)) : ∃ i ≤ j, first s i w := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i => BalancedAt w (s i)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hn : S.Nonempty := ⟨j, hjS⟩
  refine ⟨S.min' hn, S.min'_le j hjS, (Finset.mem_filter.mp (S.min'_mem hn)).2, ?_⟩
  intro l hl hb
  exact (not_le_of_gt hl) (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))

private lemma first_early {N k : ℕ} {s : Fin k → ℕ} (hs : Monotone s) {i : Fin k}
    (h : s i ≤ N) (w : Word N) : first s i w ↔ first s i (split h w).1 := by
  unfold first
  refine and_congr (balanced_early h le_rfl w) (forall_congr' fun l => ?_)
  exact ⟨fun hl hli hb => hl hli ((balanced_early h (hs hli.le) w).mpr hb),
    fun hl hli hb => hl hli ((balanced_early h (hs hli.le) w).mp hb)⟩

private lemma prob_first_and_balanced {N k : ℕ} {s : Fin k → ℕ} (hs : Monotone s)
    {i j : Fin k} (hij : i ≤ j) (hN : s j ≤ N) :
    prob N (fun w => first s i w ∧ BalancedAt w (s j)) =
      prob N (first s i) * returnProb (s j - s i) := by
  have hi : s i ≤ N := (hs hij).trans hN
  have hdiff : s j - s i ≤ N - s i := Nat.sub_le_sub_right hN _
  have hfirst : prob N (first s i) = prob (s i) (first s i) :=
    (prob_congr (first_early hs hi)).trans (prob_prefix hi (first s i))
  calc
    _ = prob N (fun w => first s i (split hi w).1 ∧ BalancedAt (split hi w).2 (s j - s i)) := by
      apply prob_congr
      intro w
      have he := first_early hs hi w
      exact ⟨fun h => ⟨he.mp h.1, (balanced_late hi (hs hij) h.1.1).mp h.2⟩,
        fun h => ⟨he.mpr h.1, (balanced_late hi (hs hij) (he.mpr h.1).1).mpr h.2⟩⟩
    _ = _ := by
      rw [prob_split hi (first s i) (fun w => BalancedAt w (s j - s i)),
        prob_balanced hdiff, hfirst]

/-- A balanced prefix at the j-th sampled time has a unique first sampled hit at or before j. -/
private lemma first_convolution {N k : ℕ} {s : Fin k → ℕ} (hs : Monotone s)
    (j : Fin k) (hN : s j ≤ N) :
    returnProb (s j) = ∑ i ∈ Finset.Iic j, prob N (first s i) * returnProb (s j - s i) := by
  calc
    _ = prob N (fun w => BalancedAt w (s j)) := (prob_balanced hN).symm
    _ = prob N (fun w => ∃ i ∈ Finset.Iic j, first s i w ∧ BalancedAt w (s j)) := by
      apply prob_congr
      intro w
      exact ⟨fun hj => by
        obtain ⟨i, hij, hi⟩ := exists_first_le s w j hj
        exact ⟨i, Finset.mem_Iic.mpr hij, hi, hj⟩,
        fun ⟨_, _, _, hj⟩ => hj⟩
    _ = ∑ i ∈ Finset.Iic j, prob N (fun w => first s i w ∧ BalancedAt w (s j)) :=
      prob_partition _ _ fun _ _ _ _ _ hi hj => first_unique hi.1 hj.1
    _ = _ := Finset.sum_congr rfl fun _ hi => prob_first_and_balanced hs (Finset.mem_Iic.mp hi) hN

private lemma prob_any_first {N k : ℕ} (s : Fin k → ℕ) :
    prob N (fun w => ∃ i, BalancedAt w (s i)) = ∑ i, prob N (first s i) := by
  calc
    _ = prob N (fun w => ∃ i ∈ Finset.univ, first s i w) := by
      apply prob_congr
      intro w
      exact ⟨fun ⟨j, hj⟩ => by
        obtain ⟨i, _, hi⟩ := exists_first_le s w j hj
        exact ⟨i, Finset.mem_univ _, hi⟩,
        fun ⟨i, _, hi⟩ => ⟨i, hi.1⟩⟩
    _ = _ := prob_partition _ _ fun _ _ _ _ _ => first_unique

private noncomputable def weight {k : ℕ} (j : Fin k) : ℝ := noReturn (k - 1 - j.val)

/-- From any starting index, the weighted return probabilities on consecutive times sum to one. -/
private lemma weight_sum {k : ℕ} (i : Fin k) :
    ∑ j ∈ Finset.Ici i, returnProb (j.val - i.val) * weight j = 1 := by
  calc
    _ = ∑ r ∈ Finset.range (k - 1 - i.val + 1), returnProb r * noReturn (k - 1 - i.val - r) := by
      apply Finset.sum_bij (fun j _ => j.val - i.val)
      · intro j _
        have hj := j.isLt
        simp only [Finset.mem_range]
        omega
      · intro j hj l hl he
        have hij : i ≤ j := Finset.mem_Ici.mp hj
        have hil : i ≤ l := Finset.mem_Ici.mp hl
        exact Fin.ext (by omega)
      · intro r hr
        have hri := Finset.mem_range.mp hr
        have hi := i.isLt
        let j : Fin k := ⟨i.val + r, by omega⟩
        exact ⟨j, Finset.mem_Ici.mpr (Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)),
          Nat.add_sub_cancel_left _ _⟩
      · intro j hj
        have hij : i ≤ j := Finset.mem_Ici.mp hj
        have he : k - 1 - j.val = k - 1 - i.val - (j.val - i.val) := by omega
        rw [weight, he]
    _ = 1 := return_convolution (k - 1 - i.val)

private noncomputable def weightedReturns {k : ℕ} (s : Fin k → ℕ) : ℝ :=
  ∑ j, returnProb (s j) * weight j

private lemma weighted_formula {N k : ℕ} {s : Fin k → ℕ} (hs : Monotone s)
    (hN : ∀ j, s j ≤ N) : weightedReturns s =
      ∑ i, prob N (first s i) * ∑ j ∈ Finset.Ici i, returnProb (s j - s i) * weight j := by
  calc
    _ = ∑ j : Fin k, ∑ i ∈ Finset.Iic j, prob N (first s i) * (returnProb (s j - s i) * weight j) := by
      unfold weightedReturns
      apply Finset.sum_congr rfl
      intro j _
      rw [first_convolution hs j (hN j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = ∑ i : Fin k, ∑ j ∈ Finset.Ici i, prob N (first s i) * (returnProb (s j - s i) * weight j) := by
      apply Finset.sum_comm'
      intro j i
      simp
    _ = _ := by simp_rw [Finset.mul_sum]

private lemma spacing {k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) {i j : Fin k} (hij : i ≤ j) :
    s i + (j.val - i.val) ≤ s j := by
  have step (n : ℕ) (hn : i.val + n < k) : s i + n ≤ s ⟨i.val + n, hn⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : i.val + n < k := by omega
      have hlt : (⟨i.val + n, hn'⟩ : Fin k) < ⟨i.val + (n + 1), hn⟩ := by
        exact Fin.lt_def.mpr (by simp)
      have hstep := hs hlt
      have hprev := ih hn'
      omega
  have he : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hj : i.val + (j.val - i.val) < k := by rw [he]; exact j.isLt
  simpa only [show (⟨i.val + (j.val - i.val), hj⟩ : Fin k) = j from Fin.ext he]
    using step (j.val - i.val) hj

/-- Increasing the gaps can only decrease each weighted sum of returns after a first hit. -/
private lemma weighted_le_hit {N k : ℕ} {s : Fin k → ℕ} (hs : StrictMono s) (hN : ∀ j, s j ≤ N) :
    weightedReturns s ≤ prob N (fun w => ∃ i, BalancedAt w (s i)) := by
  rw [weighted_formula hs.monotone hN, prob_any_first]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (prob_nonneg _ _)
  rw [← weight_sum i]
  apply Finset.sum_le_sum
  intro j hj
  have hgap := spacing hs (Finset.mem_Ici.mp hj)
  exact mul_le_mul_of_nonneg_right (returnProb_antitone (by omega)) (prob_nonneg _ _)

private lemma weighted_eq_hit_consecutive {N k a : ℕ} (hN : ∀ j : Fin k, a + j.val ≤ N) :
    weightedReturns (fun j : Fin k => a + j.val) =
      prob N (fun w => ∃ i : Fin k, BalancedAt w (a + i.val)) := by
  have hm : Monotone (fun j : Fin k => a + j.val) := fun _ _ h => Nat.add_le_add_left h a
  rw [weighted_formula hm hN, prob_any_first]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Nat.add_sub_add_left, weight_sum, mul_one]

private lemma prob_sample {N k : ℕ} (S : Finset ℕ) (s : Fin k → ℕ)
    (hs : ∀ n, n ∈ S ↔ ∃ i, s i = n) :
    prob N (fun w => ∃ i, BalancedAt w (s i)) = (hitCount N S : ℝ) / 4 ^ N := by
  have h : (event (fun w : Word N => ∃ r ∈ S, BalancedAt w r)).card = hitCount N S := by
    classical
    unfold hitCount
    congr 1
    ext w
    simp [mem_event]
  calc
    _ = prob N (fun w => ∃ r ∈ S, BalancedAt w r) := by
      apply prob_congr
      intro w
      exact ⟨fun ⟨i, hi⟩ => ⟨s i, (hs _).mpr ⟨i, rfl⟩, hi⟩,
        fun ⟨r, hr, hb⟩ => by obtain ⟨i, rfl⟩ := (hs r).mp hr; exact ⟨i, hb⟩⟩
    _ = _ := by rw [prob, h]

/-- The terminal sample attains the weighted lower bound and has the latest possible times. -/
private lemma terminal_minimizes {N k : ℕ} (hk : k ≤ N) {S : Finset ℕ} (hS : S.card = k)
    (hsub : S ⊆ Finset.Icc 1 N) : hitCount N (terminalTimes N k) ≤ hitCount N S := by
  let s := S.orderEmbOfFin hS
  let a := N + 1 - k
  let c (i : Fin k) := a + i.val
  have hs : ∀ i, s i ≤ N := fun i => (Finset.mem_Icc.mp (hsub (S.orderEmbOfFin_mem hS i))).2
  have hc : ∀ i, c i ≤ N := by
    intro i
    have hi := i.isLt
    dsimp [c, a]
    omega
  have hsc (i : Fin k) : s i ≤ c i := by
    have hi := i.isLt
    let j : Fin k := ⟨k - 1, by omega⟩
    have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (show i.val ≤ k - 1 by omega)
    have hgap := spacing s.strictMono hij
    have hlast := hs j
    change s i + (k - 1 - i.val) ≤ s j at hgap
    change s i ≤ N + 1 - k + i.val
    omega
  have hSrange (n : ℕ) : n ∈ S ↔ ∃ i, s i = n := by
    change n ∈ (S : Set ℕ) ↔ n ∈ Set.range s
    rw [Finset.range_orderEmbOfFin]
  have hCrange (n : ℕ) : n ∈ terminalTimes N k ↔ ∃ i, c i = n := by
    change n ∈ Finset.Icc a N ↔ _
    rw [Finset.mem_Icc]
    constructor
    · rintro ⟨ha, hn⟩
      have hi : n - a < k := by dsimp [a] at *; omega
      exact ⟨⟨n - a, hi⟩, Nat.add_sub_of_le ha⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Nat.le_add_right _ _, hc i⟩
  have hcompare : weightedReturns c ≤ weightedReturns s := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (returnProb_antitone (hsc i)) (prob_nonneg _ _)
  have hprob : (hitCount N (terminalTimes N k) : ℝ) / 4 ^ N ≤ (hitCount N S : ℝ) / 4 ^ N := by
    rw [← prob_sample _ c hCrange, ← prob_sample _ s hSrange, ← weighted_eq_hit_consecutive hc]
    exact hcompare.trans (weighted_le_hit s.strictMono hs)
  have hcount := (div_le_div_iff_of_pos_right (by positivity : 0 < (4 : ℝ) ^ N)).mp hprob
  exact_mod_cast hcount

end OMA.Mo211473

open OMA.Mo211473 in
theorem OMA.solution : type_of% @OMA.S_mo_211473.main := by
  intro t ht
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (t ^ 2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsq : t ^ 2 ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
  have htN : t ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt ht.le (by positivity)).mpr hsq
  have hk : ⌊t * Real.sqrt (N : ℝ)⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    calc
      _ ≤ Real.sqrt (N : ℝ) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right htN (Real.sqrt_nonneg _)
      _ = _ := Real.sq_sqrt (by positivity)
  exact ⟨hk, fun S hS hcard => terminal_minimizes hk hcard hS⟩
