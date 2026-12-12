import OMAReductions.R_oeis_a381003_R1

-- Credit: @thehalvo

namespace OMA.R_oeis_a381003_R1_H1_R1

open OMA.S_oeis_a381003

/- A finite diagram f uses zero to mark gaps at positive indices.
At each assigned center both endpoints must be assigned consistently,
or both must still be gaps. B bounds all right endpoints.

The extension argument fills every gap i up to B by t = M + i/2.
For an old center with two gaps this works because the two endpoints
have equal parity. Each new center generates four further assignments.
At the last of these centers both endpoints are again gaps. -/

/-- The first finite question asks whether a sufficiently long locally
consistent word admits a closed diagram for its bounded initial segment. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ L : ℕ, n < L ∧ ∀ w : ℕ → ℕ, w 0 = 0 →
    (∀ i, 0 < i → i < L → 0 < w i ∧
      (i + w i < L → w (i + w i) = w i + w (i - w i))) →
    (∀ i < n, w i ≤ i ^ 2) →
    ∃ (B : ℕ) (f : ℕ → ℕ), f 0 = 0 ∧ (∀ i < n, f i = w i) ∧
      ∀ i, 0 < f i → i + f i ≤ B ∧
        f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i)

/-- The remaining finite question concerns a gap at n after truncation.
A gap in a diagram of large radius admits a bounded choice,
unless the earlier prefix can itself be improved. Both alternatives
are witnessed by closed diagrams, with no infinite sequence required. -/
def H2 : Prop :=
  ∀ (n B : ℕ) (f : ℕ → ℕ), 1 < n → f 0 = 0 → f n = 0 →
    (∀ i, 2 * f i ≤ i + 2 * (n - 1) ^ 2) →
    (∃ i, 0 < f i ∧ n ^ 2 < 7 * max (i + f i) n + 1 + n / 2) →
    (∀ i, 0 < f i → i + f i ≤ B ∧
      f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i)) →
    (∀ i, 0 < i → i < n → 0 < f i ∧ f i ≤ i ^ 2) →
    ∃ (C : ℕ) (g : ℕ → ℕ), g 0 = 0 ∧
      (∀ i, 0 < g i → i + g i ≤ C ∧
        g (i + g i) = if g i < i ∧ g (i - g i) = 0 then 0 else g i + g (i - g i)) ∧
      ∃ j, 0 < j ∧ j ≤ n ∧ (∀ i < j, g i = f i) ∧ 0 < g j ∧
        (if j = n then g j ≤ n ^ 2 else g j < f j)

private theorem recover {i k B : ℕ} (hi : i ≤ B) (hk : k ≤ 11) :
    (i + k * (7 * B + 1 + i / 2)) / (7 * B + 1) = k := by
  have h := Nat.mul_le_mul hk (show i / 2 ≤ B / 2 by omega)
  have hs : i + k * (i / 2) < 7 * B + 1 := by omega
  rw [show i + k * (7 * B + 1 + i / 2) =
      i + k * (i / 2) + k * (7 * B + 1) by ring,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]

theorem grow (B : ℕ) (f : ℕ → ℕ) (hz : f 0 = 0)
    (hc : ∀ i, 0 < f i → i + f i ≤ B ∧
      f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i)) :
    ∃ g : ℕ → ℕ, g 0 = 0 ∧
      (∀ i, 0 < g i → i + g i ≤ 100 * B + 20 ∧
        g (i + g i) = if g i < i ∧ g (i - g i) = 0 then 0 else g i + g (i - g i)) ∧
      (∀ i, 0 < f i → g i = f i) ∧
      (∀ i, 0 < i → i ≤ B → f i = 0 → g i = 7 * B + 1 + i / 2) := by
  classical
  let t (i : ℕ) := 7 * B + 1 + i / 2
  let m (k : ℕ) : ℕ :=
    if k = 0 ∨ k = 1 then 1 else if k = 2 then 2 else
    if k = 4 then 3 else if k = 7 then 4 else 0
  let R (x v : ℕ) : Prop :=
    ∃ i k, 0 < i ∧ i ≤ B ∧ f i = 0 ∧ k ≤ 11 ∧ x = i + k * t i ∧ v = m k * t i
  have unique {x v w} (hv : R x v) (hw : R x w) : v = w := by
    obtain ⟨i, k, _, hi, _, hk, rfl, rfl⟩ := hv
    obtain ⟨j, l, _, hj, _, hl, he, rfl⟩ := hw
    have hkl : k = l := (recover hi hk).symm.trans
      ((congrArg (fun u => u / (7 * B + 1)) he).trans (recover hj hl))
    subst l
    have mono : StrictMono (fun u => u + k * t u) := by
      intro a b hab
      exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_left k (by dsimp [t]; omega))
    have : i = j := mono.injective he
    rw [this]
  let g (x : ℕ) := if h : ∃ v, R x v then h.choose else f x
  have gr {x v} (h : R x v) : g x = v := by
    have hex : ∃ w, R x w := ⟨v, h⟩
    exact (dif_pos hex).trans (unique hex.choose_spec h)
  have old (x : ℕ) (hx : x = 0 ∨ 0 < f x) : g x = f x := by
    have bound : x ≤ B := by
      rcases hx with rfl | h
      · omega
      · have := (hc x h).1
        omega
    apply dif_neg
    rintro ⟨v, i, k, hi, _, h0, _, he, _⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul, add_zero] at he
      subst x
      omega
    · have := Nat.le_mul_of_pos_left (t i) hk
      have hti : B < t i := by dsimp [t]; omega
      omega
  have gz := old 0 (.inl rfl) |>.trans hz
  have gap (i : ℕ) (hi : 0 < i) (hb : i ≤ B) (hf : f i = 0) : g i = t i :=
    gr ⟨i, 0, hi, hb, hf, by decide, by simp, by simp [m]⟩
  refine ⟨g, gz, ?_, fun i h => old i (.inr h), gap⟩
  intro x hx
  by_cases ho : 0 < f x
  · rw [old x (.inr ho)]
    obtain ⟨hb, he⟩ := hc x ho
    refine ⟨by omega, ?_⟩
    split at he
    · rename_i h
      have h1 := gap (x + f x) (by omega) hb he
      have h2 := gap (x - f x) (by omega) (by omega) h.2
      dsimp [t] at h1 h2
      rw [h1, h2, if_neg (by omega)]
      omega
    · rename_i h
      have hl := old (x - f x) (by omega)
      rw [old (x + f x) (.inr (by omega)), hl, if_neg h]
      exact he
  have hr : R x (g x) := by
    dsimp only [g] at hx ⊢
    split
    · rename_i h
      exact h.choose_spec
    · rename_i h
      rw [dif_neg h] at hx
      omega
  obtain ⟨i, k, hi, hb, hf, hk, he, hv⟩ := hr
  have table (j : ℕ) (hj : j ≤ 11) : g (i + j * t i) = m j * t i :=
    gr ⟨i, j, hi, hb, hf, hj, rfl, rfl⟩
  have a0 := gap i hi hb hf
  have a1 := table 1 (by decide)
  have a2 := table 2 (by decide)
  have a3 := table 3 (by decide)
  have a4 := table 4 (by decide)
  have a7 := table 7 (by decide)
  have a11 := table 11 (by decide)
  norm_num [m] at a1 a2 a3 a4 a7 a11
  have ti : t i > B := by dsimp [t]; omega
  have ts : t i ≤ 8 * B + 1 := by dsimp [t]; omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 := by
    by_contra h
    push Not at h
    simp [m, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] at hv
    omega
  rw [hv, he]
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · norm_num [m]
    rw [if_neg (by omega), Nat.sub_eq_zero_of_le (by omega), gz]
    omega
  · norm_num [m]
    rw [show i + t i + t i = i + 2 * t i by omega, a2, a0, if_neg (by omega)]
    omega
  · norm_num [m]
    rw [show i + 2 * t i + 2 * t i = i + 4 * t i by omega, a4, a0, if_neg (by omega)]
    omega
  · norm_num [m]
    rw [show i + 4 * t i + 3 * t i = i + 7 * t i by omega, a7,
        show i + 4 * t i - 3 * t i = i + t i by omega, a1, if_neg (by omega)]
    omega
  · norm_num [m]
    rw [show i + 7 * t i + 4 * t i = i + 11 * t i by omega, a11,
        show i + 7 * t i - 4 * t i = i + 3 * t i by omega, a3, if_pos (by omega)]
    omega

/-- Every finite closed diagram extends to a valid infinite sequence.
No bound on later values or compactness hypothesis is needed. -/
theorem extendDiagram (B : ℕ) (f : ℕ → ℕ) (hz : f 0 = 0)
    (hc : ∀ i, 0 < f i → i + f i ≤ B ∧
      f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i)) :
    ∃ b, Valid b ∧ ∀ i, 0 < f i → b i = f i := by
  classical
  let P (n : ℕ) (a : ℕ → ℕ) : Prop :=
    a 0 = 0 ∧ (∀ i, 0 < i → i < n → 0 < a i) ∧
      ∃ C : ℕ, ∀ i, 0 < a i → i + a i ≤ C ∧
        a (i + a i) = if a i < i ∧ a (i - a i) = 0 then 0 else a i + a (i - a i)
  have base : P 0 f := ⟨hz, by intro i hi hn; omega, B, hc⟩
  have step (n : ℕ) (a : {a // P n a}) :
      ∃ b : {a // P (n + 1) a}, ∀ i, 0 < a.val i → b.val i = a.val i := by
    obtain ⟨h0, _, C, hC⟩ := a.property
    have larger (i : ℕ) (hi : 0 < a.val i) :
        i + a.val i ≤ C + n ∧
          a.val (i + a.val i) =
            if a.val i < i ∧ a.val (i - a.val i) = 0 then 0 else a.val i + a.val (i - a.val i) :=
      ⟨(hC i hi).1.trans (Nat.le_add_right _ _), (hC i hi).2⟩
    obtain ⟨g, hg0, hgc, keep, fill⟩ := grow (C + n) a.val h0 larger
    refine ⟨⟨g, hg0, ?_, _, hgc⟩, keep⟩
    intro i hi hin
    rcases Nat.eq_zero_or_pos (a.val i) with h | h
    · rw [fill i hi (by omega) h]
      omega
    · rw [keep i h]
      exact h
  let row : ∀ n : ℕ, {a // P n a} :=
    Nat.rec ⟨f, base⟩ (fun n a => (step n a).choose)
  have keep (i n : ℕ) (hi : 0 < (row n).val i) :
      (row (n + 1)).val i = (row n).val i := (step n (row n)).choose_spec i hi
  have persist (i n : ℕ) (hi : 0 < (row n).val i) :
      ∀ m, n ≤ m → (row m).val i = (row n).val i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      exact (keep i m (ih.symm ▸ hi)).trans ih
  let b (i : ℕ) := (row (i + 1)).val i
  have bz : b 0 = 0 := (row 1).property.1
  have bp (i : ℕ) (hi : 0 < i) : 0 < b i :=
    (row (i + 1)).property.2.1 i hi (by omega)
  have agree (n i : ℕ) (hi : 0 < (row n).val i) : b i = (row n).val i := by
    have ip : 0 < i := by
      by_contra! h
      rw [show i = 0 by omega, (row n).property.1] at hi
      omega
    exact (persist i (i + 1) (bp i ip) (max (i + 1) n) (le_max_left ..)).symm.trans
      (persist i n hi _ (le_max_right ..))
  refine ⟨b, ⟨bz, ?_⟩, agree 0⟩
  intro i hi
  refine ⟨bp i hi, ?_⟩
  rw [OMA.R_oeis_a381003_R1.shift_eq bz]
  obtain ⟨h0, hpos, _, hrow⟩ := (row (i + 1)).property
  have eqn := (hrow i (bp i hi)).2
  change (row (i + 1)).val (i + b i) =
    if b i < i ∧ (row (i + 1)).val (i - b i) = 0 then 0
    else b i + (row (i + 1)).val (i - b i) at eqn
  rw [if_neg (by
    rintro ⟨h, h'⟩
    have := hpos (i - b i) (by omega) (by omega)
    omega)] at eqn
  have left : b (i - b i) = (row (i + 1)).val (i - b i) := by
    rcases Nat.eq_zero_or_pos (i - b i) with h | h
    · rw [h, bz, h0]
    · exact agree (i + 1) (i - b i) (hpos (i - b i) h (by omega))
  rw [left, agree (i + 1) (i + b i) (by rw [eqn]; exact Nat.add_pos_left (bp i hi) _)]
  exact eqn.symm

/-- Retain only the assignments with 2f(i) ≤ i + H.
For a center with two positive endpoints, the thresholds on the
two endpoints are equivalent by the equation at that center. -/
theorem trim (H B : ℕ) (f : ℕ → ℕ) (hz : f 0 = 0)
    (hc : ∀ i, 0 < f i → i + f i ≤ B ∧
      f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i)) :
    let a (i : ℕ) := if 2 * f i ≤ i + H then f i else 0
    a 0 = 0 ∧ ∀ i, 0 < a i → i + a i ≤ B ∧
      a (i + a i) = if a i < i ∧ a (i - a i) = 0 then 0 else a i + a (i - a i) := by
  intro a
  refine ⟨by simp [a, hz], ?_⟩
  intro i hi
  have keep : 2 * f i ≤ i + H := by
    by_contra h
    simp [a, h] at hi
  have hai : a i = f i := if_pos keep
  rw [hai] at hi ⊢
  obtain ⟨bd, eqn⟩ := hc i hi
  refine ⟨bd, ?_⟩
  by_cases left : f i < i
  · by_cases gap : f (i - f i) = 0
    · rw [if_pos ⟨left, gap⟩] at eqn
      simp [a, gap, eqn, left]
    · rw [if_neg (by omega)] at eqn
      have same : 2 * f (i + f i) ≤ i + f i + H ↔
          2 * f (i - f i) ≤ i - f i + H := by omega
      dsimp only [a]
      by_cases h : 2 * f (i - f i) ≤ i - f i + H
      · rw [if_pos (same.mpr h)]
        simp [h, gap, eqn]
      · simp [mt same.mp h, h, left]
  · rw [if_neg (by omega), Nat.sub_eq_zero_of_le (by omega), hz, add_zero] at eqn
    simp [a, left, Nat.sub_eq_zero_of_le (by omega : i ≤ f i), hz, eqn,
      show 2 * f i ≤ i + f i + H by omega]

private theorem finiteChoice (shorten : H2)
    (n B : ℕ) (f : ℕ → ℕ) (hn : 1 < n) (hf : f 0 = 0)
    (hc : ∀ i, 0 < f i → i + f i ≤ B ∧
      f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i))
    (hp : ∀ i, 0 < i → i < n → 0 < f i ∧ f i ≤ i ^ 2) :
    ∃ (C : ℕ) (g : ℕ → ℕ), g 0 = 0 ∧
      (∀ i, 0 < g i → i + g i ≤ C ∧
        g (i + g i) = if g i < i ∧ g (i - g i) = 0 then 0 else g i + g (i - g i)) ∧
      ∃ j, 0 < j ∧ j ≤ n ∧ (∀ i < j, g i = f i) ∧ 0 < g j ∧
        (if j = n then g j ≤ n ^ 2 else g j < f j) := by
  let H := 2 * (n - 1) ^ 2
  let a (i : ℕ) := if 2 * f i ≤ i + H then f i else 0
  have ha : a 0 = 0 ∧ ∀ i, 0 < a i → i + a i ≤ B ∧
      a (i + a i) = if a i < i ∧ a (i - a i) = 0 then 0 else a i + a (i - a i) :=
    trim H B f hf hc
  have agree (i : ℕ) (hi : i < n) : a i = f i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact ha.1.trans hf.symm
    have he := (hp i h hi).2.trans (Nat.pow_le_pow_left (by omega : i ≤ n - 1) 2)
    exact if_pos (by dsimp [H]; omega)
  have threshold (i : ℕ) : 2 * a i ≤ i + H := by
    dsimp only [a]
    split <;> omega
  rcases Nat.eq_zero_or_pos (a n) with gap | pos
  · by_cases large : ∃ i, 0 < a i ∧ n ^ 2 < 7 * max (i + a i) n + 1 + n / 2
    · obtain ⟨C, g, g0, gc, j, hj, hjn, same, gj, bound⟩ :=
        shorten n B a hn ha.1 gap threshold large ha.2 (fun i hi hin => by
          rw [agree i hin]
          exact hp i hi hin)
      refine ⟨C, g, g0, gc, j, hj, hjn, fun i hi =>
        (same i hi).trans (agree i (by omega)), gj, ?_⟩
      by_cases h : j = n
      · simpa [h] using bound
      · simpa [h, agree j (by omega)] using bound
    · have small (i : ℕ) (hi : 0 < a i) :
          7 * max (i + a i) n + 1 + n / 2 ≤ n ^ 2 :=
        le_of_not_gt (fun h => large ⟨i, hi, h⟩)
      have s1 := small 1 (by rw [agree 1 hn]; exact (hp 1 (by decide) hn).1)
      let L := (n ^ 2 - (1 + n / 2)) / 7
      have nl : n ≤ L := by dsimp [L]; omega
      have size : 7 * L + 1 + n / 2 ≤ n ^ 2 := by dsimp [L]; omega
      have upper (i : ℕ) (hi : 0 < a i) : i + a i ≤ L := by
        have := small i hi
        dsimp [L]
        omega
      obtain ⟨g, g0, gc, keep, fill⟩ := grow L a ha.1
        (fun i hi => ⟨upper i hi, (ha.2 i hi).2⟩)
      have h := fill n (by omega) nl gap
      refine ⟨_, g, g0, gc, n, by omega, le_rfl, ?_, by omega, by simpa [h] using size⟩
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact g0.trans hf.symm
      exact (keep i (by rw [agree i hi]; exact (hp i hip hi).1)).trans (agree i hi)
  · refine ⟨B, a, ha.1, ha.2, n, by omega, le_rfl, agree, pos, ?_⟩
    rw [if_pos rfl]
    have t := threshold n
    dsimp only [H] at t
    have eq : (n - 1 + 1) ^ 2 = n ^ 2 := by rw [Nat.sub_add_cancel (by omega)]
    nlinarith only [t, eq, show n = n - 1 + 1 by omega, hn]

theorem main : H1 → H2 → OMA.R_oeis_a381003_R1.H1 := by
  intro fit shorten b hb
  have bound (n : ℕ) : b n ≤ n ^ 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 1 < n
      · obtain ⟨L, hL, extend⟩ := fit n hn
        obtain ⟨B, f, hf0, agree, hfc⟩ := extend b hb.1.1 (by
          intro i hi _
          have h := hb.1.2 i hi
          exact ⟨h.1, fun _ => by rw [← h.2, OMA.R_oeis_a381003_R1.shift_eq hb.1.1]⟩) ih
        obtain ⟨C, g, hg0, hgc, j, hj, hjn, same, hgj, hjb⟩ :=
          finiteChoice shorten n B f hn hf0 hfc (by
            intro i hi hin
            rw [agree i hin]
            exact ⟨(hb.1.2 i hi).1, ih i hin⟩)
        obtain ⟨c, hc, hcfix⟩ := extendDiagram C g hg0 hgc
        have least := hb.2 c hc j (by
          intro i hij
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · rw [hb.1.1, hc.1]
          have he := (same i hij).trans (agree i (by omega))
          rw [hcfix i (he.symm ▸ (hb.1.2 i hip).1), he])
        rw [hcfix j hgj] at least
        split at hjb
        · rename_i he
          subst j
          exact least.trans hjb
        · rw [agree j (by omega)] at hjb
          omega
      · interval_cases n
        · simp [hb.1.1]
        · have h := hb.2 _ OMA.R_oeis_a381003_R1.half_valid 1 (by
            intro i hi
            rw [show i = 0 by omega, hb.1.1])
          simpa using h
  exact fun n _ _ => bound n

end OMA.R_oeis_a381003_R1_H1_R1
