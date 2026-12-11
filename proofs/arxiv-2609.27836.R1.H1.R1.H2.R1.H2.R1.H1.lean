import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1

-- Credit: @survexman
-- A rooted path ending in state one is 0^p 1^u E 1^v with E an excursion above state one.
-- Moving the final ones to the front as zeros and shifting down (z -> sh (R z v)) gives a
-- path of mass type (rooted, ending in state one, count test on the right window), and the map
-- z -> (sh (R z v), u - 1, v - 1) is a bijection between supports. The same peel gives the
-- recursion massSum (r+1) = a^2 twoBlocks massSum r; the base case is the terminal-ones family,
-- so a * massSum r = excursionMass a L r and lowEndEnergy = a * shallowEdge * excursionMass.


open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836


namespace OMAArxLow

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


/-! ## Low end: peeling state one from both sides -/

private lemma occupation_eq_sum' {m n : ℕ} (v : Fin n → Fin m) (i : Fin m) :
    occupation v i = ∑ k : Fin n, if v k = i then 1 else 0 := by
  rw [occupation, ← Finset.sum_filter, Finset.card_eq_sum_ones]

private def cnt {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (i : Fin (d + 1)) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), if extendPath w m = i then 1 else 0

private lemma cnt_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (i : Fin (d + 1)) :
    cnt w i = ∑ k : Fin (n + 1), if w k = i then 1 else 0 := by
  unfold cnt
  rw [← Fin.sum_univ_eq_sum_range (fun m => if extendPath w m = i then 1 else 0)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [extendPath_eq]

private lemma left_cnt {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (i : Fin (d + 1)) :
    leftCounts w i + (if w (Fin.last n) = i then 1 else 0) = cnt w i := by
  rw [cnt_eq, Fin.sum_univ_castSucc, leftCounts, occupation_eq_sum']

private lemma right_cnt {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (i : Fin (d + 1)) :
    rightCounts w i + (if w 0 = i then 1 else 0) = cnt w i := by
  rw [cnt_eq, Fin.sum_univ_succ, rightCounts, occupation_eq_sum']
  ring

private def R {r n : ℕ} (z : OMA.S_arxiv_2609_27836.Path (r + 3) n) (v : ℕ) :
    OMA.S_arxiv_2609_27836.Path (r + 3) n :=
  fun k => if k.val < v then 0 else z ⟨k.val - v, by omega⟩

private def unR {r n : ℕ} (y : OMA.S_arxiv_2609_27836.Path (r + 3) n) (v : ℕ) :
    OMA.S_arxiv_2609_27836.Path (r + 3) n :=
  fun k => if h : k.val + v ≤ n then y ⟨k.val + v, by omega⟩ else 1

private lemma ext_R {r n : ℕ} (z : OMA.S_arxiv_2609_27836.Path (r + 3) n) (v m : ℕ) (hm : m ≤ n) :
    extendPath (R z v) m = if m < v then 0 else extendPath z (m - v) := by
  unfold extendPath R
  have h1 : min m n = m := min_eq_left hm
  have h2 : min (m - v) n = m - v := min_eq_left (by omega)
  simp only [h1, h2]

private lemma ext_le {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) (hm : m ≤ n) :
    extendPath w m = w ⟨m, by omega⟩ := by
  unfold extendPath
  simp only [min_eq_left hm]

/-- The shape of a path ending in a block of `v` ones after its last state two. -/
private def Trail {r n : ℕ} (z : OMA.S_arxiv_2609_27836.Path (r + 3) n) (v : ℕ) : Prop :=
  1 ≤ v ∧ v < n ∧ (z 0).val = 0 ∧
    (∀ m, n + 1 ≤ m + v → m ≤ n → (extendPath z m).val = 1) ∧
    (extendPath z (n - v)).val = 2

private lemma cnt_R {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v)
    (i : Fin (r + 3)) :
    cnt z i + v * (if (0 : Fin (r + 3)) = i then 1 else 0) =
      cnt (R z v) i + v * (if (1 : Fin (r + 3)) = i then 1 else 0) := by
  obtain ⟨hv1, hvn, h0, htr, h2⟩ := ht
  unfold cnt
  have e1 : Finset.range (n + 1) = Finset.range ((n + 1 - v) + v) := by congr 1; omega
  have e2 : Finset.range (n + 1) = Finset.range (v + (n + 1 - v)) := by congr 1; omega
  conv_lhs => rw [e1, Finset.sum_range_add]
  conv_rhs => rw [e2, Finset.sum_range_add]
  have hA : ∀ x ∈ Finset.range v, (if extendPath z (n + 1 - v + x) = i then 1 else 0) =
      (if (1 : Fin (r + 3)) = i then 1 else 0) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have := htr (n + 1 - v + x) (by omega) (by omega)
    have e : extendPath z (n + 1 - v + x) = 1 := Fin.ext (by simpa using this)
    rw [e]
  have hB : ∀ x ∈ Finset.range v, (if extendPath (R z v) x = i then 1 else 0) =
      (if (0 : Fin (r + 3)) = i then 1 else 0) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [ext_R z v x (by omega), if_pos hx']
  have hC : ∀ x ∈ Finset.range (n + 1 - v), (if extendPath (R z v) (v + x) = i then 1 else 0) =
      (if extendPath z x = i then 1 else 0) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [ext_R z v (v + x) (by omega), if_neg (show ¬ (v + x < v) by omega), Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma residual_00 {d : ℕ} (a : ℝ) : residual (d := d) a 0 0 0 = 1 := by
  simp [residual]

private lemma prod_range' {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (f : Fin (d + 1) → Fin (d + 1) → ℝ) :
    (∏ k : Fin n, f (w k.castSucc) (w k.succ)) =
      ∏ m ∈ Finset.range n, f (extendPath w m) (extendPath w (m + 1)) := by
  rw [← Fin.prod_univ_eq_prod_range (fun m => f (extendPath w m) (extendPath w (m + 1)))]
  exact Finset.prod_congr rfl fun k _ => congrArg₂ f
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma prod_R {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v)
    (a : ℝ) :
    (∏ k : Fin n, residual a 0 (z k.castSucc) (z k.succ)) =
      a * (1 - a) ^ (v - 1) * ∏ k : Fin n, residual a 0 (R z v k.castSucc) (R z v k.succ) := by
  obtain ⟨hv1, hvn, h0, htr, h2⟩ := ht
  rw [prod_range' z (residual a 0), prod_range' (R z v) (residual a 0)]
  have e1 : Finset.range n = Finset.range ((n - v) + v) := by congr 1; omega
  have e2 : Finset.range n = Finset.range (v + (n - v)) := by congr 1; omega
  conv_lhs => rw [e1, Finset.prod_range_add]
  conv_rhs => rw [e2, Finset.prod_range_add]
  have hA : (∏ x ∈ Finset.range v,
      residual a 0 (extendPath z (n - v + x)) (extendPath z (n - v + x + 1))) = a * (1 - a) ^ (v - 1) := by
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    rw [Finset.prod_range_succ']
    have hfirst : residual a 0 (extendPath z (n - (v' + 1) + 0)) (extendPath z (n - (v' + 1) + 0 + 1)) = a := by
      have e3 : (extendPath z (n - (v' + 1) + 0 + 1)).val = 1 := htr _ (by omega) (by omega)
      have e4 : (extendPath z (n - (v' + 1) + 0)).val = 2 := by simpa using h2
      unfold residual
      rw [if_pos (Or.inr (by omega))]
    have hrest : ∀ x ∈ Finset.range v', residual a 0 (extendPath z (n - (v' + 1) + (x + 1)))
        (extendPath z (n - (v' + 1) + (x + 1) + 1)) = 1 - a := by
      intro x hx
      have hx' := Finset.mem_range.mp hx
      have e3 : (extendPath z (n - (v' + 1) + (x + 1))).val = 1 := htr _ (by omega) (by omega)
      have e4 : (extendPath z (n - (v' + 1) + (x + 1) + 1)).val = 1 := htr _ (by omega) (by omega)
      have f3 : extendPath z (n - (v' + 1) + (x + 1)) = 1 := Fin.ext (by simpa using e3)
      have f4 : extendPath z (n - (v' + 1) + (x + 1) + 1) = 1 := Fin.ext (by simpa using e4)
      rw [f3, f4]
      simp [residual]
    rw [hfirst, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_range]
    simp only [Nat.add_sub_cancel]
    ring
  have hB : (∏ x ∈ Finset.range v,
      residual a 0 (extendPath (R z v) x) (extendPath (R z v) (x + 1))) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have e3 : extendPath (R z v) x = 0 := by rw [ext_R z v x (by omega), if_pos hx']
    have e4 : extendPath (R z v) (x + 1) = 0 := by
      rw [ext_R z v (x + 1) (by omega)]
      by_cases hx1 : x + 1 < v
      · rw [if_pos hx1]
      · rw [if_neg hx1, show x + 1 - v = 0 by omega, ext_le z 0 (by omega)]
        exact Fin.ext h0
    rw [e3, e4, residual_00]
  have hC : ∀ x ∈ Finset.range (n - v), residual a 0 (extendPath (R z v) (v + x))
      (extendPath (R z v) (v + x + 1)) = residual a 0 (extendPath z x) (extendPath z (x + 1)) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [ext_R z v (v + x) (by omega), ext_R z v (v + x + 1) (by omega),
      if_neg (show ¬ (v + x < v) by omega), if_neg (show ¬ (v + x + 1 < v) by omega),
      Nat.add_sub_cancel_left, show v + x + 1 - v = x + 1 by omega]
  rw [hA, hB, Finset.prod_congr rfl hC]
  ring

private lemma degree_R {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v) :
    degree z = degree (R z v) := by
  obtain ⟨hv1, hvn, h0, htr, h2⟩ := ht
  unfold degree
  rw [edge_sum_range z rise, edge_sum_range (R z v) rise]
  have hR0 : (R z v 0).val = 0 := by simp [R, show 0 < v by omega]
  rw [h0, hR0]
  have e1 : Finset.range n = Finset.range ((n - v) + v) := by congr 1; omega
  have e2 : Finset.range n = Finset.range (v + (n - v)) := by congr 1; omega
  conv_lhs => rw [e1, Finset.sum_range_add]
  conv_rhs => rw [e2, Finset.sum_range_add]
  have hA : ∀ x ∈ Finset.range v, rise (extendPath z (n - v + x)) (extendPath z (n - v + x + 1)) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have e4 : (extendPath z (n - v + x + 1)).val = 1 := htr _ (by omega) (by omega)
    have e3 : 1 ≤ (extendPath z (n - v + x)).val := by
      rcases Nat.eq_zero_or_pos x with hx0 | hx0
      · subst hx0; simp at h2 ⊢; omega
      · have := htr (n - v + x) (by omega) (by omega); omega
    unfold rise
    rw [if_neg]
    rw [Fin.lt_def]; omega
  have hB : ∀ x ∈ Finset.range v, rise (extendPath (R z v) x) (extendPath (R z v) (x + 1)) = 0 := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have e3 : extendPath (R z v) x = 0 := by rw [ext_R z v x (by omega), if_pos hx']
    have e4 : extendPath (R z v) (x + 1) = 0 := by
      rw [ext_R z v (x + 1) (by omega)]
      by_cases hx1 : x + 1 < v
      · rw [if_pos hx1]
      · rw [if_neg hx1, show x + 1 - v = 0 by omega, ext_le z 0 (by omega)]
        exact Fin.ext h0
    rw [e3, e4]; simp [rise]
  have hC : ∀ x ∈ Finset.range (n - v), rise (extendPath (R z v) (v + x))
      (extendPath (R z v) (v + x + 1)) = rise (extendPath z x) (extendPath z (x + 1)) := by
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [ext_R z v (v + x) (by omega), ext_R z v (v + x + 1) (by omega),
      if_neg (show ¬ (v + x < v) by omega), if_neg (show ¬ (v + x + 1 < v) by omega),
      Nat.add_sub_cancel_left, show v + x + 1 - v = x + 1 by omega]
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, Finset.sum_congr rfl hC]
  simp


private noncomputable def massTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (y : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if y 0 = 0 ∧ y (Fin.last n) = 1 ∧ degree y = r + 1 then
    (∏ k : Fin n, residual a 0 (y k.castSucc) (y k.succ)) * countTest r a L (rightCounts y) ^ 2
  else 0

private noncomputable def gate (r : ℕ) (a : ℝ) (L c : ℕ) : ℝ :=
  if L + 1 < c then 0 else shallow a (upperBound r) ^ c

private lemma counts_R {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v)
    (hl : z (Fin.last n) = 1) (h0' : R z v 0 = 0) :
    (∀ i : Fin (r + 3), 2 ≤ i.val → leftCounts z i = rightCounts (R z v) i ∧
      rightCounts z i = rightCounts (R z v) i) ∧
    leftCounts z 1 + 1 = rightCounts (R z v) 1 + v ∧ rightCounts z 1 = rightCounts (R z v) 1 + v := by
  have hz0 : z 0 = 0 := Fin.ext ht.2.2.1
  have key := cnt_R ht
  have L1 := left_cnt z
  have R1 := right_cnt z
  have R2 := right_cnt (R z v)
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have k := key i
    have l := L1 i
    have r1 := R1 i
    have r2 := R2 i
    have n0 : (0 : Fin (r + 3)) ≠ i := fun e => by rw [← e] at hi; simp at hi
    have n1 : (1 : Fin (r + 3)) ≠ i := fun e => by rw [← e] at hi; simp at hi
    rw [hl, if_neg n1] at l
    rw [hz0, if_neg n0] at r1
    rw [h0', if_neg n0] at r2
    rw [if_neg n0] at k
    rw [if_neg n1] at k
    omega
  · have k := key 1
    have l := L1 1
    have r2 := R2 1
    have n01 : (0 : Fin (r + 3)) ≠ 1 := by simp
    rw [hl, if_pos rfl] at l
    rw [h0', if_neg n01] at r2
    rw [if_neg n01, if_pos rfl] at k
    omega
  · have k := key 1
    have r1 := R1 1
    have r2 := R2 1
    have n01 : (0 : Fin (r + 3)) ≠ 1 := by simp
    rw [hz0, if_neg n01] at r1
    rw [h0', if_neg n01] at r2
    rw [if_neg n01, if_pos rfl] at k
    omega

private lemma trail_last {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v) :
    z (Fin.last n) = 1 := by
  have := ht.2.2.2.1 n (by have := ht.1; omega) le_rfl
  rw [ext_le z n le_rfl] at this
  apply Fin.ext
  simp only [Fin.val_one]
  exact this

private lemma R_zero {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v) :
    R z v 0 = 0 := by
  simp [R, show 0 < v by have := ht.1; omega]

private lemma R_last {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v) :
    (R z v (Fin.last n)).val = 2 := by
  have h2 := ht.2.2.2.2
  rw [ext_le z (n - v) (by omega)] at h2
  simp only [R, Fin.val_last, show ¬ n < v by have := ht.2.1; omega, if_false]
  exact h2

private lemma sh_ends {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v) :
    sh (R z v) 0 = 0 ∧ sh (R z v) (Fin.last n) = 1 := by
  constructor
  · apply Fin.ext; simp [sh, R_zero ht]
  · apply Fin.ext; simp only [sh, R_last ht]; rfl

/-- Peeling state one from a path of mass type. -/
private lemma mass_peel {r n L : ℕ} {a : ℝ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v p q : ℕ}
    (ht : Trail z v) (hg : Good (R z v) p q) :
    massTerm (r + 1) a L z =
      a * (1 - a) ^ (v - 1) * (a * (1 - a) ^ (q - p - 1)) * gate r a L (q - p + v) ^ 2 *
        massTerm r a L (sh (R z v)) := by
  have hl := trail_last ht
  have hz0 : z 0 = 0 := Fin.ext ht.2.2.1
  obtain ⟨hs0, hsl⟩ := sh_ends ht
  obtain ⟨hc, -, hc1⟩ := counts_R ht hl (R_zero ht)
  have hdeg : degree z = degree (sh (R z v)) + 1 := by rw [degree_R ht, degree_shift hg]
  have hct : countTest (r + 1) a L (rightCounts z) =
      gate r a L (q - p + v) * countTest r a L (rightCounts (sh (R z v))) := by
    rw [countTest_shift r a L (rightCounts z) (rightCounts (sh (R z v)))]
    · rw [hc1, ones_right hg]; rfl
    · intro i i' h1 h2
      rw [(hc i (by omega)).2]
      exact occ_shift _ i i' h1 h2
  unfold massTerm
  by_cases hd : degree (sh (R z v)) = r + 1
  · rw [if_pos ⟨hz0, hl, by omega⟩, if_pos ⟨hs0, hsl, hd⟩, prod_R ht, prod_shift hg, hct]
    ring
  · rw [if_neg (fun h => hd (by omega)), if_neg (fun h => hd h.2.2)]
    ring

/-- Peeling state one from a rooted path ending in state one. -/
private lemma low_peel {r n L : ℕ} {a : ℝ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v p q : ℕ}
    (ht : Trail z v) (hg : Good (R z v) p q) :
    (if z (Fin.last n) = 1 then rootedTerm (r + 1) a L z else 0) =
      a * (1 - a) ^ (v - 1) * (a * (1 - a) ^ (q - p - 1)) *
        (gate r a L (q - p + v - 1) - gate r a L (q - p + v)) ^ 2 *
        massTerm r a L (sh (R z v)) := by
  have hl := trail_last ht
  have hz0 : z 0 = 0 := Fin.ext ht.2.2.1
  obtain ⟨hs0, hsl⟩ := sh_ends ht
  obtain ⟨hc, hc0, hc1⟩ := counts_R ht hl (R_zero ht)
  have hdeg : degree z = degree (sh (R z v)) + 1 := by rw [degree_R ht, degree_shift hg]
  have hctR : countTest (r + 1) a L (rightCounts z) =
      gate r a L (q - p + v) * countTest r a L (rightCounts (sh (R z v))) := by
    rw [countTest_shift r a L (rightCounts z) (rightCounts (sh (R z v)))]
    · rw [hc1, ones_right hg]; rfl
    · intro i i' h1 h2
      rw [(hc i (by omega)).2]
      exact occ_shift _ i i' h1 h2
  have hctL : countTest (r + 1) a L (leftCounts z) =
      gate r a L (q - p + v - 1) * countTest r a L (rightCounts (sh (R z v))) := by
    rw [countTest_shift r a L (leftCounts z) (rightCounts (sh (R z v)))]
    · rw [show leftCounts z 1 = q - p + v - 1 by rw [ones_right hg] at hc0; omega]; rfl
    · intro i i' h1 h2
      rw [(hc i (by omega)).1]
      exact occ_shift _ i i' h1 h2
  have hn0 : z (Fin.last n) ≠ 0 := by rw [hl]; simp
  rw [if_pos hl]
  unfold rootedTerm coefficient massTerm testDiff
  rw [if_pos ⟨hz0, hn0⟩]
  by_cases hd : degree (sh (R z v)) = r + 1
  · rw [if_pos (by omega), if_pos ⟨hs0, hsl, hd⟩, prod_R ht, prod_shift hg, hctR, hctL]
    ring
  · rw [if_neg (fun h => hd (by omega)), if_neg (fun h => hd h.2.2)]
    ring


/-! ## Extracting the block structure -/

private lemma trail_of {r n : ℕ} (z : OMA.S_arxiv_2609_27836.Path (r + 3) n) (hw : admissible z)
    (hd : degree z = r + 2) (h0 : z 0 = 0) (hl : z (Fin.last n) = 1)
    (htop : ∃ j, z j = Fin.last (r + 2)) :
    ∃ v p q, Trail z v ∧ Good (R z v) p q := by
  classical
  obtain ⟨j, hj⟩ := htop
  have hjv : (z j).val = r + 2 := by rw [hj]; simp
  have h0v : (z 0).val = 0 := by rw [h0]; rfl
  have hlv : (z (Fin.last n)).val = 1 := by rw [hl]; simp
  obtain ⟨hu, hf⟩ := leading_mountain z hw hd hj
  obtain ⟨z1, hz1, hz1n, H1⟩ := threshold z hw hd hj (c := 1) (by omega) (by omega)
  let P : ℕ → Prop := fun k => 2 ≤ (extendPath z k).val
  have hPj : P j.val := by
    show 2 ≤ (extendPath z j.val).val
    rw [extendPath_eq]; omega
  have hex : ∃ k, P k := ⟨j.val, hPj⟩
  let q0 := Nat.find hex
  have hq0 : P q0 := Nat.find_spec hex
  have hq0min : ∀ k < q0, ¬ P k := fun k hk => Nat.find_min hex hk
  have hq0j : q0 ≤ j.val := Nat.find_min' hex hPj
  let e := Nat.findGreatest P n
  have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hje : j.val ≤ e := Nat.le_findGreatest hjn hPj
  have hen : e ≤ n := Nat.findGreatest_le n
  have hPe : P e := Nat.findGreatest_spec hjn hPj
  have hgr : ∀ k, e < k → k ≤ n → ¬ P k := fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hzk : ∀ k (hk : k ≤ n), (extendPath z k).val = (z ⟨k, by omega⟩).val := fun k hk => by
    rw [ext_le z k hk]
  -- the last position is a one
  have hen' : e < n := by
    rcases Nat.lt_or_ge e n with h | h
    · exact h
    · have : e = n := le_antisymm hen h
      have hp := hPe
      simp only [P, this, hzk n le_rfl] at hp
      have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this] at hp; omega
  have hq0pos : 1 ≤ q0 := by
    by_contra hc
    have : q0 = 0 := by omega
    have hp := hq0
    simp only [P, this, hzk 0 (by omega)] at hp
    have : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    rw [this] at hp; omega
  -- values in the four ranges
  have vals : ∀ k (hk : k ≤ n),
      (k < z1 → (z ⟨k, by omega⟩).val = 0) ∧ (z1 ≤ k → k < q0 → (z ⟨k, by omega⟩).val = 1) ∧
      (q0 ≤ k → k ≤ e → 2 ≤ (z ⟨k, by omega⟩).val) ∧ (e < k → (z ⟨k, by omega⟩).val = 1) := by
    intro k hk
    have a1 := (H1 ⟨k, by omega⟩).1
    have a2 := (H1 ⟨k, by omega⟩).2
    simp only at a1 a2
    refine ⟨fun h => by have := a1 h; omega, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
    · have := a2 h
      have hn := hq0min k h'
      simp only [P, hzk k hk, not_le] at hn
      omega
    · rcases le_total k j.val with hkj | hjk
      · have hq0' : q0 ≤ n := by omega
        have := hu (show (⟨q0, by omega⟩ : Fin (n + 1)) ∈ Set.Iic j from Fin.mk_le_of_le_val hq0j)
          (show (⟨k, by omega⟩ : Fin (n + 1)) ∈ Set.Iic j from Fin.mk_le_of_le_val hkj)
          (Fin.mk_le_mk.mpr h)
        have hp := hq0
        simp only [P, hzk q0 hq0'] at hp
        exact le_trans hp this
      · have := hf (show (⟨k, by omega⟩ : Fin (n + 1)) ∈ Set.Ici j from Fin.le_def.mpr hjk)
          (show (⟨e, by omega⟩ : Fin (n + 1)) ∈ Set.Ici j from Fin.le_def.mpr hje)
          (Fin.mk_le_mk.mpr h')
        have hp := hPe
        simp only [P, hzk e hen] at hp
        exact le_trans hp this
    · have hz1q : z1 ≤ k := by
        by_contra hc
        have := a1 (by omega)
        have hp := hPe
        simp only [P, hzk e hen] at hp
        -- e ≥ q0 ≥ ... ; k > e ≥ z1 would follow; derive contradiction via monotonicity
        have : (z ⟨e, by omega⟩).val < 1 := (H1 ⟨e, by omega⟩).1 (by simp; omega)
        omega
      have := a2 hz1q
      have hn := hgr k h hk
      simp only [P, hzk k hk, not_le] at hn
      omega
  have hz1q0 : z1 < q0 := by
    by_contra hc
    have hq0n : q0 ≤ n := by omega
    have hadm := (hw ⟨q0 - 1, by omega⟩).1
    simp only [Fin.succ_mk, Fin.castSucc_mk] at hadm
    have e1 : (⟨q0 - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨q0, by omega⟩ := Fin.ext (by simp; omega)
    rw [e1] at hadm
    have hp := hq0
    simp only [P, hzk q0 hq0n] at hp
    have := (vals (q0 - 1) (by omega)).1 (by omega)
    omega
  have hze : (z ⟨e, by omega⟩).val = 2 := by
    have hp := hPe
    simp only [P, hzk e hen] at hp
    have hadm := (hw ⟨e, by omega⟩).2
    simp only [Fin.succ_mk, Fin.castSucc_mk] at hadm
    have := (vals (e + 1) (by omega)).2.2.2 (by omega)
    omega
  refine ⟨n - e, z1 + (n - e), q0 + (n - e), ⟨by omega, by omega, h0v, fun m hm hmn => ?_, ?_⟩,
    ⟨by omega, by omega, by omega, fun k => ⟨fun hk => ?_, fun hk hk' => ?_, fun hk => ?_⟩⟩⟩
  · rw [hzk m hmn]; exact (vals m hmn).2.2.2 (by omega)
  · rw [hzk (n - (n - e)) (by omega)]
    have : (⟨n - (n - e), by omega⟩ : Fin (n + 1)) = ⟨e, by omega⟩ := Fin.ext (by simp; omega)
    rw [this]; exact hze
  · simp only [R]
    split_ifs with h
    · rfl
    · exact (vals (k.val - (n - e)) (by omega)).1 (by omega)
  · simp only [R]
    rw [if_neg (by omega)]
    exact (vals (k.val - (n - e)) (by omega)).2.1 (by omega) (by omega)
  · simp only [R]
    rw [if_neg (by omega)]
    have := k.isLt
    exact (vals (k.val - (n - e)) (by omega)).2.2.1 (by omega) (by omega)


/-! ## The inverse construction and the bijection -/

private lemma mass_shape {r n L : ℕ} {a : ℝ} (hn : (r + 2) * (L + 1) < n)
    (y : OMA.S_arxiv_2609_27836.Path (r + 2) n) (h : massTerm r a L y ≠ 0) :
    (y (Fin.last n)).val = 1 ∧ ∃ Z, L + 3 ≤ Z ∧ Z ≤ n ∧ ∀ k : Fin (n + 1),
      (k.val < Z → (y k).val = 0) ∧ (Z ≤ k.val → 1 ≤ (y k).val) := by
  classical
  unfold massTerm at h
  by_cases hc : y 0 = 0 ∧ y (Fin.last n) = 1 ∧ degree y = r + 1
  swap
  · simp [hc] at h
  rw [if_pos hc] at h
  obtain ⟨h0, hl, hd⟩ := hc
  have hw : admissible y := by
    by_contra hw
    exact h (by rw [residual_prod_eq_zero y hw 0, zero_mul])
  have hct : countTest r a L (rightCounts y) ≠ 0 := by
    intro e; exact h (by rw [e]; ring)
  obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hct)
  have hlv : (y (Fin.last n)).val = 1 := by rw [hl]; simp
  have h0v : (y 0).val = 0 := by rw [h0]; rfl
  obtain ⟨Z, hZ1, hZn, H⟩ := threshold y hw hd hj (c := 1) (by omega) (by omega)
  refine ⟨hlv, Z, ?_, hZn, fun k => ⟨fun hk => by have := (H k).1 hk; omega, (H k).2⟩⟩
  have hb := zeros_bound (L := L) (fun i : Fin n => y i.succ) (counts_le_of_test hct)
  have hz : occupation (fun i : Fin n => y i.succ) 0 ≤ Z - 1 := by
    unfold occupation
    calc (Finset.univ.filter fun i : Fin n => y i.succ = 0).card
        ≤ (Finset.univ.filter fun i : Fin n => i.val + 1 < Z).card :=
          Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hc
            have := (H i.succ).2 (by simp; omega)
            rw [hi] at this; simp at this)
      _ = ((Finset.range n).filter fun m => m + 1 < Z).card := card_fin_filter (fun m => m + 1 < Z)
      _ ≤ (Finset.range (Z - 1)).card := Finset.card_le_card (fun m hm => by
            simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega)
      _ = Z - 1 := Finset.card_range _
  have : (r + 2) * (L + 1) = (r + 1) * (L + 1) + (L + 1) := by ring
  omega

private lemma zero_count {d n : ℕ} (y : OMA.S_arxiv_2609_27836.Path (d + 1) n) {Z : ℕ} (hZn : Z ≤ n)
    (H : ∀ k : Fin (n + 1), (k.val < Z → (y k).val = 0) ∧ (Z ≤ k.val → 1 ≤ (y k).val)) :
    leftCounts y 0 = Z := by
  classical
  unfold leftCounts occupation
  have : ∀ i : Fin n, (y i.castSucc = 0) ↔ i.val < Z := by
    intro i
    constructor
    · intro hi
      by_contra hc
      have := (H i.castSucc).2 (by simp; omega)
      rw [hi] at this; simp at this
    · intro hi
      exact Fin.ext ((H i.castSucc).1 (by simpa using hi))
  simp only [this]
  rw [card_fin_filter (fun m => m < Z)]
  have : (Finset.range n).filter (fun m => m < Z) = Finset.range Z := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

private lemma R_unR {r n : ℕ} (Y : OMA.S_arxiv_2609_27836.Path (r + 3) n) (v : ℕ)
    (hY : ∀ k : Fin (n + 1), k.val < v → Y k = 0) : R (unR Y v) v = Y := by
  funext k
  unfold R unR
  by_cases h : k.val < v
  · rw [if_pos h, hY k h]
  · rw [if_neg h, dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext; simp; omega

private lemma unR_R {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v : ℕ} (ht : Trail z v) :
    unR (R z v) v = z := by
  funext k
  unfold unR R
  by_cases h : k.val + v ≤ n
  · rw [dif_pos h, if_neg (by simp)]
    congr 1
    apply Fin.ext; simp
  · rw [dif_neg h]
    have := ht.2.2.2.1 k.val (by omega) (by omega)
    rw [extendPath_eq] at this
    apply Fin.ext
    simp only [Fin.val_one]
    omega

private lemma trail_unique {r n : ℕ} {z : OMA.S_arxiv_2609_27836.Path (r + 3) n} {v₁ v₂ : ℕ}
    (h₁ : Trail z v₁) (h₂ : Trail z v₂) : v₁ = v₂ := by
  by_contra hc
  rcases Nat.lt_or_gt_of_ne hc with h | h
  · have a := h₁.2.2.2.2
    have b := h₂.2.2.2.1 (n - v₁) (by have := h₂.2.1; omega) (by omega)
    omega
  · have a := h₂.2.2.2.2
    have b := h₁.2.2.2.1 (n - v₂) (by have := h₁.2.1; omega) (by omega)
    omega

private lemma good_unique {r n : ℕ} {Y : OMA.S_arxiv_2609_27836.Path (r + 3) n} {p₁ q₁ p₂ q₂ : ℕ}
    (h₁ : Good Y p₁ q₁) (h₂ : Good Y p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := le_antisymm (good_q_eq h₁ h₂ rfl) (good_q_eq h₂ h₁ rfl)
  refine ⟨?_, hq⟩
  by_contra hc
  rcases Nat.lt_or_gt_of_ne hc with h | h
  · let k : Fin (n + 1) := ⟨p₁, by have := h₁.2.1; have := h₁.2.2.1; omega⟩
    have a := (h₁.2.2.2 k).2.1 le_rfl h₁.2.1
    have b := (h₂.2.2.2 k).1 h
    omega
  · let k : Fin (n + 1) := ⟨p₂, by have := h₂.2.1; have := h₂.2.2.1; omega⟩
    have a := (h₂.2.2.2 k).2.1 le_rfl h₂.2.1
    have b := (h₁.2.2.2 k).1 h
    omega

/-- The lift of a mass path by `u` ones before and `v` ones after. -/
private def build {r n : ℕ} (y : OMA.S_arxiv_2609_27836.Path (r + 2) n) (u v : ℕ) :
    OMA.S_arxiv_2609_27836.Path (r + 3) n :=
  unR (lift y (leftCounts y 0 - u) (leftCounts y 0)) v

private lemma build_spec {r n : ℕ} (y : OMA.S_arxiv_2609_27836.Path (r + 2) n) {Z u v : ℕ}
    (hl : (y (Fin.last n)).val = 1) (hZn : Z ≤ n)
    (H : ∀ k : Fin (n + 1), (k.val < Z → (y k).val = 0) ∧ (Z ≤ k.val → 1 ≤ (y k).val))
    (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u + v + 1 ≤ Z) :
    Trail (build y u v) v ∧ R (build y u v) v = lift y (Z - u) Z ∧
      Good (R (build y u v) v) (Z - u) Z ∧ sh (R (build y u v) v) = y := by
  have hZ := zero_count y hZn H
  obtain ⟨hg, hsh⟩ := lift_good (p := Z - u) (by omega) (by omega) hZn H
  have hY0 : ∀ k : Fin (n + 1), k.val < v → lift y (Z - u) Z k = 0 := by
    intro k hk
    simp [lift, show k.val < Z - u by omega]
  have hR : R (build y u v) v = lift y (Z - u) Z := by
    unfold build; rw [hZ]; exact R_unR _ v hY0
  refine ⟨⟨hv, by omega, ?_, fun m hm hmn => ?_, ?_⟩, hR, by rw [hR]; exact hg, by rw [hR]; exact hsh⟩
  · unfold build unR
    rw [hZ, dif_pos (by simp; omega)]
    simp [lift, show v < Z - u by omega]
  · rw [ext_le _ m hmn]
    unfold build unR
    rw [dif_neg (by simp; omega)]
    simp
  · rw [ext_le _ (n - v) (by omega)]
    unfold build unR
    rw [hZ, dif_pos (by simp; omega)]
    have e : (⟨(⟨n - v, by omega⟩ : Fin (n + 1)).val + v, by simp; omega⟩ : Fin (n + 1)) =
        Fin.last n := Fin.ext (by simp; omega)
    rw [e]
    simp only [lift, Fin.val_last, show ¬ n < Z - u by omega, show ¬ n < Z by omega, if_false,
      Fin.val_succ, hl]

private lemma peel_sum {r n L : ℕ} {a : ℝ} (hn : (r + 2) * (L + 1) < n)
    (T : OMA.S_arxiv_2609_27836.Path (r + 3) n → ℝ) (Hf : ℕ → ℕ → ℝ)
    (hT : ∀ z v p q, Trail z v → Good (R z v) p q →
      T z = Hf (q - p - 1) (v - 1) * massTerm r a L (sh (R z v)))
    (hne : ∀ z, T z ≠ 0 → ∃ v p q, Trail z v ∧ Good (R z v) p q)
    (hH : ∀ j k, L + 1 ≤ j + k → Hf j k = 0) :
    (∑ z, T z) = ∑ x ∈ (Finset.univ : Finset (OMA.S_arxiv_2609_27836.Path (r + 2) n)) ×ˢ
        (Finset.range (L + 1) ×ˢ Finset.range (L + 1)),
      Hf x.2.1 x.2.2 * massTerm r a L x.1 := by
  classical
  symm
  apply Finset.sum_bij_ne_zero (fun x _ _ => build x.1 (x.2.1 + 1) (x.2.2 + 1))
  · intro x _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ h₁ x₂ hx₂ h₂ heq
    obtain ⟨y₁, j₁, k₁⟩ := x₁
    obtain ⟨y₂, j₂, k₂⟩ := x₂
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hx₁ hx₂
    simp only at heq h₁ h₂
    have hm₁ : massTerm r a L y₁ ≠ 0 := fun e => h₁ (by rw [e, mul_zero])
    have hm₂ : massTerm r a L y₂ ≠ 0 := fun e => h₂ (by rw [e, mul_zero])
    obtain ⟨hl₁, Z₁, hZ₁, hZn₁, H₁⟩ := mass_shape hn y₁ hm₁
    obtain ⟨hl₂, Z₂, hZ₂, hZn₂, H₂⟩ := mass_shape hn y₂ hm₂
    have hjk₁ : j₁ + k₁ < L + 1 := by
      by_contra hc; exact h₁ (by rw [hH j₁ k₁ (by omega), zero_mul])
    have hjk₂ : j₂ + k₂ < L + 1 := by
      by_contra hc; exact h₂ (by rw [hH j₂ k₂ (by omega), zero_mul])
    obtain ⟨ht₁, -, hg₁, hs₁⟩ := build_spec y₁ (u := j₁ + 1) (v := k₁ + 1) hl₁ hZn₁ H₁
      (by omega) (by omega) (by omega)
    obtain ⟨ht₂, -, hg₂, hs₂⟩ := build_spec y₂ (u := j₂ + 1) (v := k₂ + 1) hl₂ hZn₂ H₂
      (by omega) (by omega) (by omega)
    rw [heq] at ht₁ hg₁ hs₁
    have hv := trail_unique ht₁ ht₂
    have hk : k₁ = k₂ := by omega
    subst hk
    obtain ⟨hp, hq⟩ := good_unique hg₁ hg₂
    have hy : y₁ = y₂ := hs₁.symm.trans hs₂
    subst hy
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · intro z _ hz
    obtain ⟨v, p, q, ht, hg⟩ := hne z hz
    have hTz := hT z v p q ht hg
    have hHne : Hf (q - p - 1) (v - 1) ≠ 0 := fun e => hz (by rw [hTz, e, zero_mul])
    have hmne : massTerm r a L (sh (R z v)) ≠ 0 := fun e => hz (by rw [hTz, e, mul_zero])
    have hjk : q - p - 1 + (v - 1) < L + 1 := by
      by_contra hc; exact hHne (hH _ _ (by omega))
    refine ⟨⟨sh (R z v), q - p - 1, v - 1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]; omega
    · simp only; rw [← hTz]; exact hz
    · simp only
      obtain ⟨hl, Z, hZ, hZn, H⟩ := mass_shape hn _ hmne
      have hgp := hg
      obtain ⟨hp1, hpq, hqn, HG⟩ := hgp
      have hZq : Z = q := by
        have h1 := zero_count _ hZn H
        have h2 : ∀ k : Fin (n + 1), (k.val < q → (sh (R z v) k).val = 0) ∧
            (q ≤ k.val → 1 ≤ (sh (R z v) k).val) := by
          intro k
          refine ⟨fun hk => ?_, fun hk => ?_⟩
          · simp only [sh]
            rcases Nat.lt_or_ge k.val p with h | h
            · have := (HG k).1 h; omega
            · have := (HG k).2.1 h hk; omega
          · simp only [sh]; have := (HG k).2.2 hk; omega
        have h3 := zero_count _ hqn h2
        omega
      rw [hZq] at hZn H hZ
      have hv1 : 1 ≤ v := ht.1
      obtain ⟨ht', hR', hg', hs'⟩ := build_spec (sh (R z v)) (u := q - p - 1 + 1) (v := v - 1 + 1)
        hl hZn H (by omega) (by omega) (by omega)
      rw [show v - 1 + 1 = v by omega] at ht' hR' hg' hs' ⊢
      rw [show q - (q - p - 1 + 1) = p by omega] at hR' hg'
      have hlift : lift (sh (R z v)) p q = R z v := by
        obtain ⟨hgl, hsl⟩ := lift_good (p := p) (w := sh (R z v)) hp1 hpq hZn H
        exact good_inj hgl hg hsl
      calc build (sh (R z v)) (q - p - 1 + 1) v
          = unR (R (build (sh (R z v)) (q - p - 1 + 1) v) v) v := (unR_R ht').symm
        _ = unR (lift (sh (R z v)) p q) v := by rw [hR']
        _ = unR (R z v) v := by rw [hlift]
        _ = z := unR_R ht
  · intro x hx hne'
    obtain ⟨y, j, k⟩ := x
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hx
    simp only at hne' ⊢
    have hm : massTerm r a L y ≠ 0 := fun e => hne' (by rw [e, mul_zero])
    have hjk : j + k < L + 1 := by
      by_contra hc; exact hne' (by rw [hH j k (by omega), zero_mul])
    obtain ⟨hl, Z, hZ, hZn, H⟩ := mass_shape hn y hm
    obtain ⟨ht, -, hg, hs⟩ := build_spec y (u := j + 1) (v := k + 1) hl hZn H
      (by omega) (by omega) (by omega)
    rw [hT _ _ _ _ ht hg, hs, show Z - (Z - (j + 1)) - 1 = j by omega, Nat.add_sub_cancel]

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k
private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private def shallowEdge (s x : ℝ) (L : ℕ) : ℝ :=
  (x - 1) ^ 2 * x ^ 2 * geomLinear (s * x ^ 2) L +
    ((L : ℝ) + 1) * x ^ 2 * (s * x ^ 2) ^ L

private def deepEdge (s x : ℝ) (L : ℕ) : ℝ :=
  x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 * geom (s * x ^ 2) L + x ^ 2 * (s * x ^ 2) ^ L)

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r
private def terminalOnes {n : ℕ} (i : Fin n) : OMA.S_arxiv_2609_27836.Path 2 n :=
  fun j => if i.val < j.val then 1 else 0

private lemma terminalOnes_injective (n : ℕ) :
    Function.Injective (terminalOnes (n := n)) := by
  intro i j h
  have hi := congrFun h i.succ
  have hj := congrFun h j.succ
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hnot : ¬ j.val < i.val + 1 := by exact Nat.not_lt_of_ge hij
    simp [terminalOnes, hnot] at hi
  · have hnot : ¬ i.val < j.val + 1 := by exact Nat.not_lt_of_ge hji
    simp [terminalOnes, hnot] at hj

private lemma twoStates (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> decide

private lemma terminalOnes_exists {n : ℕ} (w : OMA.S_arxiv_2609_27836.Path 2 n)
    (h₀ : w 0 = 0) (h₁ : w (Fin.last n) = 1) (hm : Monotone w) :
    ∃ i : Fin n, terminalOnes i = w := by
  have hlast : extendPath w n = 1 := (extendPath_eq w (Fin.last n)).trans h₁
  have hex : ∃ k : ℕ, extendPath w k = 1 := ⟨n, hlast⟩
  let k := Nat.find hex
  have hk : extendPath w k = 1 := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex hlast
  have hkpos : 0 < k := by
    by_contra hn
    have he : extendPath w 0 = w 0 := extendPath_eq w 0
    rw [show k = 0 by omega, he, h₀] at hk
    exact (by decide : (0 : Fin 2) ≠ 1) hk
  let i : Fin n := ⟨k - 1, by omega⟩
  refine ⟨i, ?_⟩
  funext j
  have hi : i.val = k - 1 := rfl
  by_cases hj : i.val < j.val
  · have hl : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ≤ j := by
      change k ≤ j.val
      omega
    have h := hm hl
    have he := extendPath_eq w (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1))
    rw [← he, hk] at h
    have hval : w j = 1 := le_antisymm (Fin.le_last (w j)) h
    simp [terminalOnes, hj, hval]
  · have hval : w j = 0 := by
      obtain hval | hval := twoStates (w j)
      · exact hval
      · have hb := Nat.find_min' hex ((extendPath_eq w j).trans hval)
        change k ≤ j.val at hb
        omega
    simp [terminalOnes, hj, hval]

private noncomputable def clippedPower (x : ℝ) (L k : ℕ) : ℝ :=
  if k = 0 ∨ L + 1 < k then 0 else x ^ k

private lemma countTest_two (a : ℝ) (L : ℕ) (k : Counts 2) :
    countTest 0 a L k = clippedPower (deepest a) L (k 1) := by
  have he : (∃ i : Fin 1, L + 1 < k i.succ) ↔ L + 1 < k 1 := by
    constructor
    · rintro ⟨i, hi⟩
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h, show (0 : Fin 1).succ = (1 : Fin 2) by decide] using hi
    · exact fun h => ⟨0, by rwa [show (0 : Fin 1).succ = (1 : Fin 2) by decide]⟩
  simp [countTest, clippedPower, he, show Fin.last 1 = (1 : Fin 2) from rfl]

private lemma terminalOnes_counts {n : ℕ} (i : Fin n) :
    leftCounts (terminalOnes i) 1 = i.rev.val ∧
      rightCounts (terminalOnes i) 1 = i.rev.val + 1 := by
  have hl : (Finset.univ.filter fun k : Fin n => terminalOnes i k.castSucc = 1) =
      Finset.Ioi i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    change (if i.val < k.val then (1 : Fin 2) else 0) = 1 ↔ i.val < k.val
    split_ifs <;> simp_all
  have hr : (Finset.univ.filter fun k : Fin n => terminalOnes i k.succ = 1) =
      Finset.Ici i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    change (if i.val < k.val + 1 then (1 : Fin 2) else 0) = 1 ↔ i.val ≤ k.val
    split_ifs with h
    · simp [Nat.lt_succ_iff.mp h]
    · have hnot : ¬ i.val ≤ k.val := fun hle => h (Nat.lt_succ_iff.mpr hle)
      simp [hnot]
  simp only [leftCounts, rightCounts, occupation, hl, hr,
    Fin.card_Ioi, Fin.card_Ici, Fin.val_rev]
  omega

private lemma terminalOnes_edge {n : ℕ} (a : ℝ) (i k : Fin n) :
    rise (terminalOnes i k.castSucc) (terminalOnes i k.succ) = (if k = i then 1 else 0) ∧
    residual a 0 (terminalOnes i k.castSucc) (terminalOnes i k.succ) =
      (if k = i then a else 1) * (if i < k then 1 - a else 1) := by
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hval : k.val < i.val := hki
    have h₀ : ¬ i.val < k.val := by omega
    have h₁ : ¬ i.val < k.val + 1 := by omega
    simp [terminalOnes, h₀, h₁, rise, residual, hki.ne, hki.not_gt]
  · simp [terminalOnes, rise, residual]
  · have hval : i.val < k.val := hik
    have h₁ : i.val < k.val + 1 := by omega
    simp [terminalOnes, hval, h₁, rise, residual, hik.ne.symm, hik]

private noncomputable def lowEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then rootedTerm (r + 1) a L w else 0


/-! ## Summation and closed forms -/

private noncomputable def massSum (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ y : OMA.S_arxiv_2609_27836.Path (r + 2) n, massTerm r a L y

private lemma double_sum (Φ : ℕ → ℝ) (N : ℕ) (h : ∀ m, N ≤ m → Φ m = 0) :
    (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Φ (j + k)) =
      ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * Φ m := by
  classical
  rw [← Finset.sum_product' (f := fun j k => Φ (j + k))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
    (t := Finset.range (2 * N)) (by
      intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      omega)]
  have hin : ∀ m ∈ Finset.range (2 * N),
      (∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter (fun x : ℕ × ℕ => x.1 + x.2 = m),
        Φ (x.1 + x.2)) =
      ((Finset.range N ×ˢ Finset.range N).filter (fun x : ℕ × ℕ => x.1 + x.2 = m)).card • Φ m := by
    intro m _
    rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hin]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
  · intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
    rw [h m hm.2, smul_zero]
  · intro m hm
    have hm' := Finset.mem_range.mp hm
    have hf : (Finset.range N ×ˢ Finset.range N).filter (fun x : ℕ × ℕ => x.1 + x.2 = m) =
        Finset.HasAntidiagonal.antidiagonal m := by
      ext ⟨j, k⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    rw [hf, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring

private lemma gate_lt {r : ℕ} {a : ℝ} {L c : ℕ} (h : c ≤ L + 1) :
    gate r a L c = shallow a (upperBound r) ^ c := by
  unfold gate; rw [if_neg (by omega)]

private lemma gate_gt {r : ℕ} {a : ℝ} {L c : ℕ} (h : L + 1 < c) : gate r a L c = 0 := by
  unfold gate; rw [if_pos h]

private lemma low_alg (r : ℕ) (a : ℝ) (L : ℕ) :
    (∑ m ∈ Finset.range (L + 1), ((m : ℝ) + 1) *
      (a * a * (1 - a) ^ m * (gate r a L (m + 1) - gate r a L (m + 2)) ^ 2)) =
      a * a * shallowEdge (1 - a) (shallow a (upperBound r)) L := by
  set x := shallow a (upperBound r)
  rw [Finset.sum_range_succ, gate_lt (le_refl _), gate_gt (by omega)]
  have hterm : ∀ m ∈ Finset.range L, ((m : ℝ) + 1) *
      (a * a * (1 - a) ^ m * (gate r a L (m + 1) - gate r a L (m + 2)) ^ 2) =
      a * a * ((x - 1) ^ 2 * x ^ 2 * (((m : ℝ) + 1) * ((1 - a) * x ^ 2) ^ m)) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [gate_lt (by omega), gate_lt (by omega), mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold shallowEdge geomLinear
  rw [mul_pow]
  ring

private lemma mass_alg (r : ℕ) (a : ℝ) (L : ℕ) :
    (∑ m ∈ Finset.range (L + 1), ((m : ℝ) + 1) *
      (a * a * (1 - a) ^ m * gate r a L (m + 2) ^ 2)) =
      a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L := by
  set x := shallow a (upperBound r)
  rw [Finset.sum_range_succ, gate_gt (by omega)]
  have hterm : ∀ m ∈ Finset.range L, ((m : ℝ) + 1) *
      (a * a * (1 - a) ^ m * gate r a L (m + 2) ^ 2) =
      a ^ 2 * x ^ 4 * (((m : ℝ) + 1) * ((1 - a) * x ^ 2) ^ m) := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    rw [gate_lt (by omega), mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold twoBlocks geomLinear
  ring

private lemma sum_split {r n L : ℕ} {a : ℝ} (Hf : ℕ → ℕ → ℝ) :
    (∑ x ∈ (Finset.univ : Finset (OMA.S_arxiv_2609_27836.Path (r + 2) n)) ×ˢ
        (Finset.range (L + 1) ×ˢ Finset.range (L + 1)),
      Hf x.2.1 x.2.2 * massTerm r a L x.1) =
      (∑ j ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1), Hf j k) * massSum r a L n := by
  rw [Finset.sum_product, massSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]

private lemma low_end_mass (r : ℕ) (a : ℝ) (L n : ℕ) (hn : (r + 2) * (L + 1) < n) :
    lowEndEnergy r a L n = a * a * shallowEdge (1 - a) (shallow a (upperBound r)) L *
      massSum r a L n := by
  classical
  unfold lowEndEnergy
  rw [peel_sum (a := a) hn (fun z => if z (Fin.last n) = 1 then rootedTerm (r + 1) a L z else 0)
    (fun j k => a * (1 - a) ^ k * (a * (1 - a) ^ j) *
      (gate r a L (j + k + 1) - gate r a L (j + k + 2)) ^ 2)]
  · refine (sum_split (fun j k => a * (1 - a) ^ k * (a * (1 - a) ^ j) *
      (gate r a L (j + k + 1) - gate r a L (j + k + 2)) ^ 2)).trans ?_
    rw [← low_alg r a L, ← double_sum]
    · congr 1
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [pow_add]; ring
    · intro m hm
      rw [gate_gt (by omega), gate_gt (by omega)]; ring
  · intro z v p q ht hg
    rw [low_peel ht hg]
    have hpq := hg.2.1
    have hv := ht.1
    rw [show q - p + v - 1 = q - p - 1 + (v - 1) + 1 by omega,
      show q - p + v = q - p - 1 + (v - 1) + 2 by omega]
  · intro z hz
    by_cases hl : z (Fin.last n) = 1
    swap
    · exact absurd (if_neg hl) hz
    rw [if_pos hl] at hz
    unfold rootedTerm at hz
    by_cases hr : z 0 = 0 ∧ z (Fin.last n) ≠ 0
    swap
    · exact absurd (if_neg hr) hz
    rw [if_pos hr] at hz
    unfold coefficient at hz
    by_cases hd : degree z = r + 1 + 1
    swap
    · exact absurd (if_neg hd) hz
    rw [if_pos hd] at hz
    have hw : admissible z := by
      by_contra hw
      exact hz (by rw [residual_prod_eq_zero z hw 0, zero_mul])
    have hdiff : testDiff (r + 1) a L z ≠ 0 := by
      intro e; exact hz (by rw [e]; ring)
    exact trail_of z hw hd hr.1 hl (top_of_nonzeroDiff z hdiff)
  · intro j k hjk
    rw [gate_gt (by omega), gate_gt (by omega)]; ring

private lemma mass_step (r : ℕ) (a : ℝ) (L n : ℕ) (hn : (r + 2) * (L + 1) < n) :
    massSum (r + 1) a L n = a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L *
      massSum r a L n := by
  classical
  unfold massSum
  rw [peel_sum (a := a) hn (fun z => massTerm (r + 1) a L z)
    (fun j k => a * (1 - a) ^ k * (a * (1 - a) ^ j) * gate r a L (j + k + 2) ^ 2)]
  · refine (sum_split (fun j k => a * (1 - a) ^ k * (a * (1 - a) ^ j) *
      gate r a L (j + k + 2) ^ 2)).trans ?_
    rw [← mass_alg r a L, ← double_sum]
    · rw [massSum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      rw [pow_add]; ring
    · intro m hm
      rw [gate_gt (by omega)]; ring
  · intro z v p q ht hg
    rw [mass_peel ht hg]
    have hpq := hg.2.1
    have hv := ht.1
    rw [show q - p + v = q - p - 1 + (v - 1) + 2 by omega]
  · intro z hz
    unfold massTerm at hz
    by_cases hc : z 0 = 0 ∧ z (Fin.last n) = 1 ∧ degree z = r + 1 + 1
    swap
    · exact absurd (if_neg hc) hz
    rw [if_pos hc] at hz
    have hw : admissible z := by
      by_contra hw
      exact hz (by rw [residual_prod_eq_zero z hw 0, zero_mul])
    have hct : countTest (r + 1) a L (rightCounts z) ≠ 0 := by
      intro e; exact hz (by rw [e]; ring)
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hct)
    exact trail_of z hw hc.2.2 hc.1 hc.2.1 ⟨j.succ, hj⟩
  · intro j k hjk
    rw [gate_gt (by omega)]; ring


/-! ## Base case and assembly -/

private lemma mass_two_support {a : ℝ} {L n : ℕ} (y : OMA.S_arxiv_2609_27836.Path 2 n)
    (h : massTerm 0 a L y ≠ 0) : ∃ i : Fin n, terminalOnes i = y := by
  unfold massTerm at h
  by_cases hc : y 0 = 0 ∧ y (Fin.last n) = 1 ∧ degree y = 0 + 1
  swap
  · exact absurd (if_neg hc) h
  obtain ⟨h0, h1, hd⟩ := hc
  have hw : admissible y := by
    intro k
    have hleft := (y k.castSucc).isLt
    have hright := (y k.succ).isLt
    omega
  have hm := (leading_mountain y hw hd (j := Fin.last n) h1).1
  exact terminalOnes_exists y h0 h1
    (fun i j hle => hm (Fin.le_last i) (Fin.le_last j) hle)

private lemma mass_terminal {n : ℕ} (a : ℝ) (L : ℕ) (i : Fin n) :
    massTerm 0 a L (terminalOnes i) =
      a * (1 - a) ^ i.rev.val * clippedPower (deepest a) L (i.rev.val + 1) ^ 2 := by
  have hleft : terminalOnes i 0 = 0 := by simp [terminalOnes]
  have hright : terminalOnes i (Fin.last n) = 1 := by simp [terminalOnes, i.isLt]
  have hd : degree (terminalOnes i) = 1 := by
    simp [degree, hleft, fun k : Fin n => (terminalOnes_edge a i k).1]
  have hr (k : Fin n) := (terminalOnes_edge a i k).2
  have hp : (∏ k : Fin n, residual a 0 (terminalOnes i k.castSucc) (terminalOnes i k.succ)) =
      a * (1 - a) ^ i.rev.val := by
    simp_rw [hr, Finset.prod_mul_distrib]
    have hf : (Finset.univ.filter fun k : Fin n => i < k) = Finset.Ioi i := by
      ext k
      simp
    have hstay : (∏ k : Fin n, if i < k then 1 - a else 1) = (1 - a) ^ i.rev.val := by
      rw [← Finset.prod_filter, hf, Finset.prod_const, Fin.card_Ioi, Fin.val_rev, Nat.sub_sub]
      rw [Nat.add_comm 1]
    simp [hstay]
  obtain ⟨-, hc₁⟩ := terminalOnes_counts i
  unfold massTerm
  rw [if_pos ⟨hleft, hright, hd⟩, hp, countTest_two, hc₁]

private lemma mass_base (a : ℝ) (L n : ℕ) (hn : L + 1 < n) :
    massSum 0 a L n = a * oneBlock (1 - a) (deepest a) L := by
  classical
  have hsum : massSum 0 a L n = ∑ i : Fin n, massTerm 0 a L (terminalOnes i) := by
    let S := (Finset.univ : Finset (Fin n)).image terminalOnes
    unfold massSum
    calc
      _ = ∑ w ∈ S, massTerm 0 a L w := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro w _ hw
        by_contra hne
        obtain ⟨i, hi⟩ := mass_two_support w hne
        exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      _ = _ := Finset.sum_image (terminalOnes_injective n).injOn
  rw [hsum]
  simp_rw [mass_terminal]
  have h : (∑ i : Fin n, a * (1 - a) ^ i.rev.val * clippedPower (deepest a) L (i.rev.val + 1) ^ 2) =
      ∑ i : Fin n, a * (1 - a) ^ i.val * clippedPower (deepest a) L (i.val + 1) ^ 2 :=
    Equiv.sum_comp Fin.revPerm
      (fun k : Fin n => a * (1 - a) ^ k.val * clippedPower (deepest a) L (k.val + 1) ^ 2)
  rw [h, Fin.sum_univ_eq_sum_range
    (fun t => a * (1 - a) ^ t * clippedPower (deepest a) L (t + 1) ^ 2) n]
  rw [← Finset.sum_subset (Finset.range_mono (show L + 1 ≤ n by omega))]
  · unfold oneBlock geom
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht' := Finset.mem_range.mp ht
    unfold clippedPower
    rw [if_neg (by omega), mul_pow]
    ring
  · intro t ht hnot
    have ht' : L + 1 ≤ t := by simpa using hnot
    unfold clippedPower
    rw [if_pos (Or.inr (by omega))]
    ring

private lemma excursion_mass (a : ℝ) (L : ℕ) (r : ℕ) :
    ∀ n, (r + 1) * (L + 1) < n → a * massSum r a L n = excursionMass a L r := by
  induction r with
  | zero =>
    intro n hn
    rw [mass_base a L n (by simpa using hn)]
    simp only [excursionMass]
    ring
  | succ r ih =>
    intro n hn
    have hn' : (r + 1) * (L + 1) < n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hn
    rw [mass_step r a L n hn, ← mul_assoc]
    simp only [excursionMass]
    rw [← ih n hn']
    ring

private theorem low_end (r : ℕ) (a : ℝ) (L n : ℕ) (hn : (r + 2) * (L + 1) < n) :
    lowEndEnergy r a L n =
      a * shallowEdge (1 - a) (shallow a (upperBound r)) L * excursionMass a L r := by
  have hn' : (r + 1) * (L + 1) < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hn
  rw [low_end_mass r a L n hn, ← excursion_mass a L r n hn']
  ring


end OMAArxLow

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r a L n _ _ hn
  refine (OMAArxLow.low_end r a L n hn).trans ?_
  refine congrArg₂ (· * ·) rfl ?_
  clear hn
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [OMAArxLow.excursionMass]
    rw [ih]
    rfl
