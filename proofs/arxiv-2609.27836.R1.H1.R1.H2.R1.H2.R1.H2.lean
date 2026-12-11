import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1

-- Credit: @survexman
-- A rooted path ending above state one is: a block of zeros, a single block of ones of
-- length l (l <= L + 1 by the count test), then a shorter rooted path shifted up by one.
-- The shift map w -> (w - 1, l - 1) is a bijection between the supports, the residual
-- product gains a (1 - a)^(l - 1), and the count test gains x^l with x = shallow a (upperBound r).

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMAArxHigh

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def rootedEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w

private noncomputable def highEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

private lemma reach_le_degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val ≤ degree w := by
  have h := walk_balance w hw j
  have hm := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq]
  omega

-- Reaching the top exhausts the rise budget. Every fall follows the peak.
private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])


/-! ## Shape lemmas -/

-- A path with no top-level rise after the start and admissible steps: threshold crossing.
private lemma admissible_le {d n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (d + 1) n}
    (hw : admissible w) (k : ℕ) (hk : k + 1 ≤ n) :
    (w ⟨k + 1, by omega⟩).val ≤ (w ⟨k, by omega⟩).val + 1 :=
  (hw ⟨k, by omega⟩).1


private lemma threshold {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)} (hj : w j = Fin.last d)
    {c : ℕ} (h0 : (w 0).val < c) (hl : c ≤ (w (Fin.last n)).val) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ n ∧ ∀ k : Fin (n + 1),
      (k.val < z → (w k).val < c) ∧ (z ≤ k.val → c ≤ (w k).val) := by
  classical
  obtain ⟨hu, hf⟩ := leading_mountain w hw hdeg hj
  have hex : ∃ k : ℕ, ∃ h : k < n + 1, c ≤ (w ⟨k, h⟩).val := ⟨n, by omega, hl⟩
  let z := Nat.find hex
  have hz : ∃ h : z < n + 1, c ≤ (w ⟨z, h⟩).val := Nat.find_spec hex
  have hmin : ∀ k < z, ¬ ∃ h : k < n + 1, c ≤ (w ⟨k, h⟩).val := fun k hk => Nat.find_min hex hk
  obtain ⟨hzn, hzc⟩ := hz
  have hjtop : (w j).val = d := congrArg Fin.val hj
  have hld : (w (Fin.last n)).val ≤ d := Nat.le_of_lt_succ (w (Fin.last n)).isLt
  have hzj : z ≤ j.val := by
    by_contra hc
    exact hmin j.val (by omega) ⟨j.isLt, by simp only [Fin.eta]; omega⟩
  refine ⟨z, ?_, by omega, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · by_contra hc
    have hz0 : z = 0 := by omega
    have h0' : c ≤ (w 0).val := by
      have : (⟨z, hzn⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [hz0])
      rw [this] at hzc; exact hzc
    omega
  · by_contra hc
    exact hmin k.val hk ⟨k.isLt, by simp only [Fin.eta]; omega⟩
  · rcases le_total k j with hkj | hjk
    · have := hu (show (⟨z, hzn⟩ : Fin (n + 1)) ∈ Set.Iic j from Fin.mk_le_of_le_val hzj)
        (show k ∈ Set.Iic j from hkj) (Fin.mk_le_of_le_val hk)
      exact le_trans hzc this
    · have := hf (show k ∈ Set.Ici j from hjk) (show Fin.last n ∈ Set.Ici j from Fin.le_last j)
        (Fin.le_last k)
      exact le_trans hl this

private def sh {r n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (r + 3) n) :
    OMA.S_arxiv_2609_27836.Path (r + 2) n :=
  fun k => ⟨(w k).val - 1, by have := (w k).isLt; omega⟩

private def Good {r n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (r + 3) n) (p q : ℕ) : Prop :=
  1 ≤ p ∧ p < q ∧ q ≤ n ∧ ∀ k : Fin (n + 1),
    (k.val < p → (w k).val = 0) ∧ (p ≤ k.val → k.val < q → (w k).val = 1) ∧
    (q ≤ k.val → 2 ≤ (w k).val)

private lemma good_of_ne {r n L : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 3) n)
    (hG : (if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w) ≠ 0) :
    ∃ p q, Good w p q := by
  classical
  by_cases h1 : w (Fin.last n) = 1
  · simp [h1] at hG
  rw [if_neg h1] at hG
  unfold rootedTerm at hG
  by_cases hr : w 0 = 0 ∧ w (Fin.last n) ≠ 0
  swap
  · simp [hr] at hG
  rw [if_pos hr] at hG
  unfold coefficient at hG
  by_cases hd : degree w = r + 1 + 1
  swap
  · simp [hd] at hG
  rw [if_pos hd] at hG
  have hw : admissible w := by
    by_contra hw
    exact hG (by rw [residual_prod_eq_zero w hw 0, zero_mul])
  have hdiff : testDiff (r + 1) a L w ≠ 0 := by
    intro h; exact hG (by rw [h]; ring)
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hdiff
  have h0 : (w 0).val = 0 := by rw [hr.1]; rfl
  have hl0 : (w (Fin.last n)).val ≠ 0 := fun h => hr.2 (Fin.ext h)
  have hl1 : (w (Fin.last n)).val ≠ 1 := fun h => h1 (Fin.ext h)
  obtain ⟨z1, hz1, hz1n, H1⟩ := threshold w hw hd hj (c := 1) (by omega) (by omega)
  obtain ⟨z2, hz2, hz2n, H2⟩ := threshold w hw hd hj (c := 2) (by omega) (by omega)
  refine ⟨z1, z2, hz1, ?_, hz2n, fun k => ⟨fun hk => ?_, fun hk hk' => ?_, fun hk => (H2 k).2 hk⟩⟩
  · by_contra hc
    let k : Fin n := ⟨z1 - 1, by omega⟩
    have a1 := (H1 k.castSucc).1 (by simp [k]; omega)
    have a2 := (H2 k.succ).2 (by simp [k]; omega)
    have a3 := (hw k).1
    omega
  · have := (H1 k).1 hk; omega
  · have := (H1 k).2 hk; have := (H2 k).1 hk'; omega

private lemma good_vals {r n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p q : ℕ}
    (hg : Good w p q) (k : Fin n) :
    ((k.val + 1 < p → (w k.castSucc).val = 0 ∧ (w k.succ).val = 0) ∧
     (k.val + 1 = p → (w k.castSucc).val = 0 ∧ (w k.succ).val = 1) ∧
     (p ≤ k.val → k.val + 1 < q → (w k.castSucc).val = 1 ∧ (w k.succ).val = 1) ∧
     (k.val + 1 = q → (w k.castSucc).val = 1 ∧ 2 ≤ (w k.succ).val) ∧
     (q ≤ k.val → 2 ≤ (w k.castSucc).val ∧ 2 ≤ (w k.succ).val)) := by
  obtain ⟨hp, hpq, hqn, H⟩ := hg
  have c := H k.castSucc
  have s := H k.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at c s
  refine ⟨fun h => ⟨c.1 (by omega), s.1 (by omega)⟩, fun h => ⟨c.1 (by omega), s.2.1 (by omega) (by omega)⟩,
    fun h h' => ⟨c.2.1 (by omega) (by omega), s.2.1 (by omega) (by omega)⟩,
    fun h => ⟨c.2.1 (by omega) (by omega), s.2.2 (by omega)⟩,
    fun h => ⟨c.2.2 (by omega), s.2.2 (by omega)⟩⟩

private lemma rise_shift {r n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p q : ℕ}
    (hg : Good w p q) (k : Fin n) :
    rise (w k.castSucc) (w k.succ) =
      rise (sh w k.castSucc) (sh w k.succ) + (if k.val + 1 = p then 1 else 0) := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := good_vals hg k
  have hp := hg.1
  have hpq := hg.2.1
  unfold rise sh
  simp only [Fin.lt_def]
  rcases lt_trichotomy (k.val + 1) p with h | h | h
  · obtain ⟨e1, e2⟩ := v1 h; split_ifs <;> omega
  · obtain ⟨e1, e2⟩ := v2 h; split_ifs <;> omega
  · rcases lt_trichotomy (k.val + 1) q with h' | h' | h'
    · obtain ⟨e1, e2⟩ := v3 (by omega) h'; split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := v4 h'; split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := v5 (by omega); split_ifs <;> omega

private lemma sum_indicator_eq_one {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (∑ k : Fin n, (if k.val + 1 = p then 1 else 0 : ℕ)) = 1 := by
  have : ∀ k : Fin n, (if k.val + 1 = p then 1 else 0 : ℕ) =
      if (⟨p - 1, by omega⟩ : Fin n) = k then 1 else 0 := by
    intro k
    have : (k.val + 1 = p) ↔ ((⟨p - 1, by omega⟩ : Fin n) = k) := by
      rw [Fin.ext_iff]; simp only; omega
    simp only [this]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma degree_shift {r n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p q : ℕ}
    (hg : Good w p q) : degree w = degree (sh w) + 1 := by
  unfold degree
  have h0 : (w 0).val = 0 := (hg.2.2.2 0).1 (by simp; exact hg.1)
  have h0' : (sh w 0).val = 0 := by simp [sh, h0]
  rw [h0, h0', Finset.sum_congr rfl (fun k _ => rise_shift hg k), Finset.sum_add_distrib,
    sum_indicator_eq_one hg.1 (by have := hg.2.1; have := hg.2.2.1; omega)]
  ring

private lemma residual_shift {r n : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    {p q : ℕ} (hg : Good w p q) (k : Fin n) :
    residual a 0 (w k.castSucc) (w k.succ) =
      (if k.val + 1 = p then a else if p ≤ k.val ∧ k.val + 1 < q then 1 - a else 1) *
        residual a 0 (sh w k.castSucc) (sh w k.succ) := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := good_vals hg k
  have hp := hg.1
  have hpq := hg.2.1
  unfold residual sh
  simp only [Fin.ext_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    ite_self, sub_zero]
  rcases lt_trichotomy (k.val + 1) p with h | h | h
  · obtain ⟨e1, e2⟩ := v1 h; split_ifs <;> first | (exfalso; omega) | ring1 | omega
  · obtain ⟨e1, e2⟩ := v2 h; split_ifs <;> first | (exfalso; omega) | ring1 | omega
  · rcases lt_trichotomy (k.val + 1) q with h' | h' | h'
    · obtain ⟨e1, e2⟩ := v3 (by omega) h'; split_ifs <;> first | (exfalso; omega) | ring1 | omega
    · obtain ⟨e1, e2⟩ := v4 h'; split_ifs <;> first | (exfalso; omega) | ring1 | omega
    · obtain ⟨e1, e2⟩ := v5 (by omega); split_ifs <;> first | (exfalso; omega) | ring1 | omega

private lemma factor_prod {n p q : ℕ} (a : ℝ) (hp : 1 ≤ p) (hpq : p < q) (hqn : q ≤ n) :
    (∏ k : Fin n, (if k.val + 1 = p then a else if p ≤ k.val ∧ k.val + 1 < q then 1 - a else 1)) =
      a * (1 - a) ^ (q - p - 1) := by
  classical
  rw [Fin.prod_univ_eq_prod_range
    (fun m => if m + 1 = p then a else if p ≤ m ∧ m + 1 < q then 1 - a else 1) n]
  have hsplit : ∀ m ∈ Finset.range n,
      (if m + 1 = p then a else if p ≤ m ∧ m + 1 < q then 1 - a else 1) =
        (if p - 1 = m then a else 1) * (if m ∈ Finset.Ico p (q - 1) then 1 - a else 1) := by
    intro m _
    simp only [Finset.mem_Ico]
    split_ifs <;> first | (exfalso; omega) | ring1 | omega
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq,
    Finset.prod_ite_mem, Finset.prod_const]
  have hsub : Finset.range n ∩ Finset.Ico p (q - 1) = Finset.Ico p (q - 1) := by
    ext m; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsub, Nat.card_Ico, if_pos (by simp; omega)]
  congr 2
  omega

private lemma prod_shift {r n : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    {p q : ℕ} (hg : Good w p q) :
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) =
      a * (1 - a) ^ (q - p - 1) * ∏ k : Fin n, residual a 0 (sh w k.castSucc) (sh w k.succ) := by
  rw [Finset.prod_congr rfl (fun k _ => residual_shift hg k), Finset.prod_mul_distrib,
    factor_prod a hg.1 hg.2.1 hg.2.2.1]

private lemma countTest_shift (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 3)) (k' : Counts (r + 2))
    (h : ∀ (i : Fin (r + 3)) (i' : Fin (r + 2)), i.val = i'.val + 1 → 1 ≤ i'.val → k i = k' i') :
    countTest (r + 1) a L k =
      (if L + 1 < k 1 then 0 else shallow a (upperBound r) ^ k 1) * countTest r a L k' := by
  unfold countTest
  have hlast : k (Fin.last (r + 1 + 1)) = k' (Fin.last (r + 1)) := h _ _ (by simp) (by simp)
  have hsucc : ∀ i : Fin (r + 1), k i.succ.succ = k' i.succ :=
    fun i => h _ _ (by simp) (by simp)
  have hex : (∃ i : Fin (r + 1 + 1), L + 1 < k i.succ) ↔
      (L + 1 < k 1 ∨ ∃ i : Fin (r + 1), L + 1 < k' i.succ) := by
    rw [Fin.exists_fin_succ]
    simp only [Fin.succ_zero_eq_one, hsucc]
  rw [hlast]
  by_cases h1 : L + 1 < k 1
  · rw [if_pos (Or.inr (hex.mpr (Or.inl h1))), if_pos h1, zero_mul]
  have hprod : (∏ i : Fin (r + 1), shallow a (upperBound (r + 1 - 1 - i.val)) ^ k i.succ.castSucc) =
      shallow a (upperBound r) ^ k 1 *
        ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k' i.succ.castSucc := by
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl (fun i _ => ?_))
    have e1 : r + 1 - 1 - (i.succ : Fin (r + 1)).val = r - 1 - i.val := by simp; omega
    rw [e1, h ((Fin.succ i).succ.castSucc) (i.succ.castSucc) (by simp) (by simp)]
  rw [if_neg h1]
  by_cases h2 : k' (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k' i.succ
  · rw [if_pos (by rcases h2 with h2 | h2 <;> [exact Or.inl h2; exact Or.inr (hex.mpr (Or.inr h2))]),
      if_pos h2, mul_zero]
  · have h3 : ¬ (k' (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1 + 1), L + 1 < k i.succ) := by
      rw [hex]; push_neg at h2 ⊢; exact ⟨h2.1, not_lt.mp h1, h2.2⟩
    rw [if_neg h3, if_neg h2, hprod]
    ring

private lemma occ_shift {r n : ℕ} (v : Fin n → Fin (r + 3)) (i : Fin (r + 3)) (i' : Fin (r + 2))
    (h1 : i.val = i'.val + 1) (h2 : 1 ≤ i'.val) :
    occupation v i = occupation (fun j => (⟨(v j).val - 1, by have := (v j).isLt; omega⟩ : Fin (r + 2))) i' := by
  unfold occupation
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  omega

private lemma card_fin_filter {n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin n => P j.val).card = ((Finset.range n).filter P).card := by
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj, j.isLt]
  · intro x _ y _ hxy; exact Fin.ext hxy
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨⟨m, hm.1⟩, by simp [hm.2], rfl⟩

private lemma ones_left {r n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p q : ℕ}
    (hg : Good w p q) : leftCounts w 1 = q - p := by
  classical
  unfold leftCounts occupation
  have : ∀ j : Fin n, (w j.castSucc = 1) ↔ (p ≤ j.val ∧ j.val < q) := by
    intro j
    obtain ⟨v1, v2, v3, v4, v5⟩ := good_vals hg j
    rw [Fin.ext_iff]
    simp only [Fin.val_one]
    rcases lt_trichotomy (j.val + 1) p with h | h | h
    · have := (v1 h).1; omega
    · have := (v2 h).1; omega
    · rcases lt_trichotomy (j.val + 1) q with h' | h' | h'
      · have := (v3 (by omega) h').1; omega
      · have := (v4 h').1; omega
      · have := (v5 (by omega)).1; omega
  simp only [this]
  rw [card_fin_filter (fun m => p ≤ m ∧ m < q)]
  have : (Finset.range n).filter (fun m => p ≤ m ∧ m < q) = Finset.Ico p q := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := hg.2.2.1; omega
  rw [this, Nat.card_Ico]

private lemma ones_right {r n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p q : ℕ}
    (hg : Good w p q) : rightCounts w 1 = q - p := by
  classical
  unfold rightCounts occupation
  have : ∀ j : Fin n, (w j.succ = 1) ↔ (p - 1 ≤ j.val ∧ j.val < q - 1) := by
    intro j
    obtain ⟨v1, v2, v3, v4, v5⟩ := good_vals hg j
    have hp := hg.1
    rw [Fin.ext_iff]
    simp only [Fin.val_one]
    rcases lt_trichotomy (j.val + 1) p with h | h | h
    · have := (v1 h).2; omega
    · have := (v2 h).2; omega
    · rcases lt_trichotomy (j.val + 1) q with h' | h' | h'
      · have := (v3 (by omega) h').2; omega
      · have := (v4 h').2; omega
      · have := (v5 (by omega)).2; omega
  simp only [this]
  rw [card_fin_filter (fun m => p - 1 ≤ m ∧ m < q - 1)]
  have : (Finset.range n).filter (fun m => p - 1 ≤ m ∧ m < q - 1) = Finset.Ico (p - 1) (q - 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have := hg.2.2.1; omega
  rw [this, Nat.card_Ico]
  have := hg.1; have := hg.2.1; omega

private lemma testDiff_shift {r n L : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    {p q : ℕ} (hg : Good w p q) :
    testDiff (r + 1) a L w =
      (if L + 1 < q - p then 0 else shallow a (upperBound r) ^ (q - p)) * testDiff r a L (sh w) := by
  unfold testDiff
  rw [countTest_shift r a L (leftCounts w) (leftCounts (sh w))
      (fun i i' h1 h2 => occ_shift _ i i' h1 h2),
    countTest_shift r a L (rightCounts w) (rightCounts (sh w))
      (fun i i' h1 h2 => occ_shift _ i i' h1 h2),
    ones_left hg, ones_right hg]
  ring

private lemma term_shift {r n L : ℕ} {a : ℝ} {w : OMA.S_arxiv_2609_27836.Path (r + 3) n}
    {p q : ℕ} (hg : Good w p q) :
    (if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w) =
      (if q - p ≤ L + 1 then a * (1 - a) ^ (q - p - 1) * shallow a (upperBound r) ^ (2 * (q - p))
        else 0) * rootedTerm r a L (sh w) := by
  obtain ⟨hp, hpq, hqn, H⟩ := hg
  have hlast : 2 ≤ (w (Fin.last n)).val := (H (Fin.last n)).2.2 (by simp; omega)
  have h0 : (w 0).val = 0 := (H 0).1 (by simp; omega)
  have hn1 : w (Fin.last n) ≠ 1 := fun e => by rw [e] at hlast; simp at hlast
  have hn0 : w (Fin.last n) ≠ 0 := fun e => by rw [e] at hlast; simp at hlast
  have hw0 : w 0 = 0 := Fin.ext h0
  have hs0 : sh w 0 = 0 := Fin.ext (by simp [sh, h0])
  have hsl : sh w (Fin.last n) ≠ 0 := fun e => by
    have := congrArg Fin.val e; simp [sh] at this; omega
  have hg : Good w p q := ⟨hp, hpq, hqn, H⟩
  have eL : rootedTerm (r + 1) a L w = coefficient (r + 1) a L w := by
    unfold rootedTerm; rw [if_pos ⟨hw0, hn0⟩]
  have eR : rootedTerm r a L (sh w) = coefficient r a L (sh w) := by
    unfold rootedTerm; rw [if_pos ⟨hs0, hsl⟩]
  rw [if_neg hn1, eL, eR]
  unfold coefficient
  have hdeg := degree_shift hg
  rw [prod_shift hg, testDiff_shift hg]
  have hpow : shallow a (upperBound r) ^ (2 * (q - p)) = (shallow a (upperBound r) ^ (q - p)) ^ 2 := by
    rw [← pow_mul, mul_comm]
  rw [hpow]
  split_ifs <;> first | ring1 | (exfalso; omega)

private lemma sum_occupation {m n : ℕ} (v : Fin n → Fin m) : (∑ i, occupation v i) = n := by
  classical
  unfold occupation
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (v x))]
  simp

private lemma counts_le_of_test {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : ∀ i : Fin (r + 1), k i.succ ≤ L + 1 := by
  intro i
  by_contra hc
  exact h (if_pos (Or.inr ⟨i, by omega⟩))

private lemma zeros_bound {r n L : ℕ} (v : Fin n → Fin (r + 2))
    (hk : ∀ i : Fin (r + 1), occupation v i.succ ≤ L + 1) :
    n ≤ occupation v 0 + (r + 1) * (L + 1) := by
  have hs := sum_occupation v
  rw [Fin.sum_univ_succ] at hs
  have : (∑ i : Fin (r + 1), occupation v i.succ) ≤ (r + 1) * (L + 1) := by
    calc (∑ i : Fin (r + 1), occupation v i.succ) ≤ ∑ _i : Fin (r + 1), (L + 1) :=
          Finset.sum_le_sum (fun i _ => hk i)
      _ = (r + 1) * (L + 1) := by simp
  omega

private lemma shape_of_rooted {r n L : ℕ} {a : ℝ} (hn : (r + 2) * (L + 1) < n)
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) (h : rootedTerm r a L w ≠ 0) :
    ∃ q, L + 2 ≤ q ∧ q ≤ n ∧ ∀ k : Fin (n + 1),
      (k.val < q → (w k).val = 0) ∧ (q ≤ k.val → 1 ≤ (w k).val) := by
  classical
  unfold rootedTerm at h
  by_cases hr : w 0 = 0 ∧ w (Fin.last n) ≠ 0
  swap
  · simp [hr] at h
  rw [if_pos hr] at h
  unfold coefficient at h
  by_cases hd : degree w = r + 1
  swap
  · simp [hd] at h
  rw [if_pos hd] at h
  have hw : admissible w := by
    by_contra hw
    exact h (by rw [residual_prod_eq_zero w hw 0, zero_mul])
  have hdiff : testDiff r a L w ≠ 0 := by
    intro e; exact h (by rw [e]; ring)
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hdiff
  have h0 : (w 0).val = 0 := by rw [hr.1]; rfl
  have hl0 : (w (Fin.last n)).val ≠ 0 := fun e => hr.2 (Fin.ext e)
  obtain ⟨z, hz1, hzn, H⟩ := threshold w hw hd hj (c := 1) (by omega) (by omega)
  refine ⟨z, ?_, hzn, fun k => ⟨fun hk => by have := (H k).1 hk; omega, (H k).2⟩⟩
  -- count the zeros in a window whose test does not vanish
  have hz0 : ∀ v : Fin n → Fin (r + 2), (∀ i : Fin n, v i = 0 → i.val < z) →
      occupation v 0 ≤ z := by
    intro v hv
    unfold occupation
    calc (Finset.univ.filter fun i : Fin n => v i = 0).card
        ≤ (Finset.univ.filter fun i : Fin n => i.val < z).card :=
          Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hv i hi)
      _ = ((Finset.range n).filter fun m => m < z).card := card_fin_filter (fun m => m < z)
      _ ≤ (Finset.range z).card := Finset.card_le_card (fun m hm => by
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
      _ = z := Finset.card_range z
  have hpos : ∀ i : Fin (n + 1), w i = 0 → i.val < z := by
    intro i hi
    by_contra hc
    have := (H i).2 (by omega)
    rw [hi] at this; simp at this
  by_cases hL : countTest r a L (leftCounts w) = 0
  · have hR : countTest r a L (rightCounts w) ≠ 0 := by
      intro e; exact hdiff (by unfold testDiff; rw [hL, e, sub_self])
    have hb := zeros_bound (L := L) (fun i : Fin n => w i.succ) (counts_le_of_test hR)
    have hz := hz0 (fun i : Fin n => w i.succ) (fun i hi => by
      have := hpos i.succ hi; simp at this; omega)
    have : (r + 2) * (L + 1) = (r + 1) * (L + 1) + (L + 1) := by ring
    omega
  · have hb := zeros_bound (L := L) (fun i : Fin n => w i.castSucc) (counts_le_of_test hL)
    have hz := hz0 (fun i : Fin n => w i.castSucc) (fun i hi => by
      have := hpos i.castSucc hi; simpa using this)
    have : (r + 2) * (L + 1) = (r + 1) * (L + 1) + (L + 1) := by ring
    omega

private def lift {r n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) (p q : ℕ) :
    OMA.S_arxiv_2609_27836.Path (r + 3) n :=
  fun k => if k.val < p then 0 else if k.val < q then 1 else (w k).succ

private lemma lift_good {r n : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 2) n} {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (H : ∀ k : Fin (n + 1), (k.val < q → (w k).val = 0) ∧ (q ≤ k.val → 1 ≤ (w k).val)) :
    Good (lift w p q) p q ∧ sh (lift w p q) = w := by
  refine ⟨⟨hp, hpq, hqn, fun k => ⟨fun hk => ?_, fun hk hk' => ?_, fun hk => ?_⟩⟩, ?_⟩
  · simp [lift, hk]
  · simp [lift, show ¬ k.val < p by omega, hk']
  · have := (H k).2 hk
    simp [lift, show ¬ k.val < p by omega, show ¬ k.val < q by omega]; omega
  · funext k
    apply Fin.ext
    simp only [sh, lift]
    by_cases h1 : k.val < p
    · simp [h1]; have := (H k).1 (by omega); omega
    · by_cases h2 : k.val < q
      · simp [h1, h2]; have := (H k).1 h2; omega
      · simp [h1, h2]

private lemma good_q_eq {r n : ℕ} {w₁ w₂ : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p₁ q₁ p₂ q₂ : ℕ}
    (h₁ : Good w₁ p₁ q₁) (h₂ : Good w₂ p₂ q₂) (hs : sh w₁ = sh w₂) : q₁ ≤ q₂ := by
  by_contra hc
  let k : Fin (n + 1) := ⟨q₂, by have := h₂.2.2.1; omega⟩
  have e := congrArg Fin.val (congrFun hs k)
  simp only [sh] at e
  have a2 := (h₂.2.2.2 k).2.2 (le_refl _)
  have a1 : (w₁ k).val ≤ 1 := by
    rcases lt_or_ge k.val p₁ with h | h
    · have := (h₁.2.2.2 k).1 h; omega
    · have := (h₁.2.2.2 k).2.1 h (by simp [k]; omega); omega
  omega

private lemma good_inj {r n : ℕ} {w₁ w₂ : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p q : ℕ}
    (h₁ : Good w₁ p q) (h₂ : Good w₂ p q) (hs : sh w₁ = sh w₂) : w₁ = w₂ := by
  funext k
  apply Fin.ext
  rcases lt_or_ge k.val p with h | h
  · rw [(h₁.2.2.2 k).1 h, (h₂.2.2.2 k).1 h]
  rcases lt_or_ge k.val q with h' | h'
  · rw [(h₁.2.2.2 k).2.1 h h', (h₂.2.2.2 k).2.1 h h']
  · have e := congrArg Fin.val (congrFun hs k)
    simp only [sh] at e
    have := (h₁.2.2.2 k).2.2 h'
    have := (h₂.2.2.2 k).2.2 h'
    omega

private theorem high_end (r : ℕ) (a : ℝ) (L n : ℕ) (hn : (r + 2) * (L + 1) < n) :
    highEndEnergy r a L n =
      a * oneBlock (1 - a) (shallow a (upperBound r)) L * rootedEnergy r a L n := by
  classical
  set x := shallow a (upperBound r) with hx
  have hR : a * oneBlock (1 - a) x L * rootedEnergy r a L n =
      ∑ y ∈ (Finset.univ : Finset (OMA.S_arxiv_2609_27836.Path (r + 2) n)).sigma
          (fun _ => Finset.range (L + 1)),
        a * x ^ 2 * ((1 - a) * x ^ 2) ^ y.2 * rootedTerm r a L y.1 := by
    rw [Finset.sum_sigma]
    unfold rootedEnergy oneBlock geom
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only []
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hR]
  unfold highEndEnergy
  apply Finset.sum_bij_ne_zero (fun w _ _ => (⟨sh w, leftCounts w 1 - 1⟩ :
    (_ : OMA.S_arxiv_2609_27836.Path (r + 2) n) × ℕ))
  · intro w _ hne
    obtain ⟨p, q, hg⟩ := good_of_ne w hne
    rw [term_shift hg] at hne
    have hle : q - p ≤ L + 1 := by
      by_contra hc; exact hne (by rw [if_neg hc, zero_mul])
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
    rw [ones_left hg]; omega
  · intro w₁ _ h₁ w₂ _ h₂ heq
    obtain ⟨p₁, q₁, g₁⟩ := good_of_ne w₁ h₁
    obtain ⟨p₂, q₂, g₂⟩ := good_of_ne w₂ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hs, hl⟩ := heq
    rw [ones_left g₁, ones_left g₂] at hl
    have hq : q₁ = q₂ := le_antisymm (good_q_eq g₁ g₂ hs) (good_q_eq g₂ g₁ hs.symm)
    have hp : p₁ = p₂ := by
      have := g₁.2.1; have := g₂.2.1; omega
    subst hq hp
    exact good_inj g₁ g₂ hs
  · intro y hy hne
    obtain ⟨w', j⟩ := y
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hy
    have hrt : rootedTerm r a L w' ≠ 0 := fun e => hne (by simp only; rw [e, mul_zero])
    obtain ⟨q, hq, hqn, H⟩ := shape_of_rooted hn w' hrt
    obtain ⟨hg, hsh⟩ := lift_good (p := q - (j + 1)) (by omega) (by omega) hqn H
    refine ⟨lift w' (q - (j + 1)) q, Finset.mem_univ _, ?_, ?_⟩
    · rw [term_shift hg, hsh, if_pos (by omega)]
      have hpos : a * (1 - a) ^ (q - (q - (j + 1)) - 1) * x ^ (2 * (q - (q - (j + 1)))) =
          a * x ^ 2 * ((1 - a) * x ^ 2) ^ j := by
        rw [show q - (q - (j + 1)) - 1 = j by omega, show q - (q - (j + 1)) = j + 1 by omega,
          mul_pow, ← pow_mul]
        ring
      rw [hpos]; exact hne
    · rw [hsh, ones_left hg]
      congr 1
      omega
  · intro w _ hne
    obtain ⟨p, q, hg⟩ := good_of_ne w hne
    rw [term_shift hg, ones_left hg]
    have hle : q - p ≤ L + 1 := by
      by_contra hc; rw [term_shift hg] at hne; exact hne (by rw [if_neg hc, zero_mul])
    rw [if_pos hle]
    simp only
    have hq1 : q - p = (q - p - 1) + 1 := by have := hg.2.1; omega
    rw [hq1]
    simp only [Nat.add_sub_cancel]
    rw [mul_pow, ← pow_mul]
    ring

end OMAArxHigh

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro r a L n _ _ hn
  exact OMAArxHigh.high_end r a L n hn
