import OMAReductions.R_oeis_a047873_R1


namespace HonakerGeneral

open scoped BigOperators

theorem integer_pair (candidates forbidden : Finset ℤ) (target : ℤ)
    (hsep : ∀ a ∈ candidates, a < target - a)
    (hcard : forbidden.card < candidates.card) :
    ∃ a ∈ candidates, a ∉ forbidden ∧ target - a ∉ forbidden := by
  classical
  by_contra! hn
  let f := fun a => if a ∈ forbidden then a else target - a
  have hf : Set.MapsTo f candidates forbidden := by
    intro a ha
    dsimp only [f]
    split_ifs with hab
    · exact hab
    · exact hn a ha hab
  have hi : Set.InjOn f candidates := by
    intro a ha b hb hab
    have hsa := hsep a ha
    have hsb := hsep b hb
    dsimp only [f] at hab
    split_ifs at hab <;> omega
  have hle := Finset.card_le_card_of_injOn f hf hi
  omega

theorem safe_pair (available : Finset ℤ) (L U target : ℤ)
    (hlow : 2 * L + 2 * ((Finset.Icc L U \ available).card : ℤ) + 1 ≤ target)
    (hhigh : target ≤ 2 * U - 2 * ((Finset.Icc L U \ available).card : ℤ) - 1) :
    ∃ a ∈ available, ∃ b ∈ available,
      L ≤ a ∧ a < b ∧ b ≤ U ∧ a + b = target := by
  classical
  let holes := Finset.Icc L U \ available
  let lo := max L (target - U)
  let candidates := Finset.Icc lo (lo + (holes.card : ℤ))
  have hnonneg : (0 : ℤ) ≤ holes.card := by positivity
  have hlo : 2 * (lo + (holes.card : ℤ)) + 1 ≤ target := by
    dsimp only [lo]
    rcases le_total L (target - U) with h | h
    · rw [max_eq_right h]
      dsimp only [holes] at *
      omega
    · rw [max_eq_left h]
      dsimp only [holes] at *
      omega
  have hmem (a : ℤ) (ha : a ∈ candidates) :
      L ≤ a ∧ a < target - a ∧ target - a ≤ U := by
    have ha' := Finset.mem_Icc.mp ha
    have hL : L ≤ lo := le_max_left _ _
    have hU : target - U ≤ lo := le_max_right _ _
    omega
  have hc : holes.card < candidates.card := by
    dsimp only [candidates]
    rw [Int.card_Icc]
    omega
  obtain ⟨a, ha, haf, hbf⟩ := integer_pair candidates holes target
    (fun a ha => (hmem a ha).2.1) hc
  have h := hmem a ha
  have hain : a ∈ Finset.Icc L U := Finset.mem_Icc.mpr (by omega)
  have hbin : target - a ∈ Finset.Icc L U := Finset.mem_Icc.mpr (by omega)
  have haa : a ∈ available := by
    by_contra hnot
    exact haf (Finset.mem_sdiff.mpr ⟨hain, hnot⟩)
  have hba : target - a ∈ available := by
    by_contra hnot
    exact hbf (Finset.mem_sdiff.mpr ⟨hbin, hnot⟩)
  exact ⟨a, haa, target - a, hba, h.1, h.2.1, h.2.2, by omega⟩

theorem separated_pair (forbidden : Finset ℤ) (L U target gap : ℤ)
    (hgap : 1 ≤ gap)
    (hlow : 2 * L + 2 * (forbidden.card : ℤ) + gap ≤ target)
    (hhigh : target ≤ 2 * U - 2 * (forbidden.card : ℤ) - gap) :
    ∃ a ∉ forbidden, ∃ b ∉ forbidden,
      L ≤ a ∧ a + gap ≤ b ∧ b ≤ U ∧ a + b = target := by
  classical
  let lo := max L (target - U)
  let candidates := Finset.Icc lo (lo + (forbidden.card : ℤ))
  have hnonneg : (0 : ℤ) ≤ forbidden.card := by positivity
  have hlo : 2 * (lo + (forbidden.card : ℤ)) + gap ≤ target := by
    dsimp only [lo]
    rcases le_total L (target - U) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  have hmem (a : ℤ) (ha : a ∈ candidates) :
      L ≤ a ∧ a + gap ≤ target - a ∧ target - a ≤ U := by
    have ha' := Finset.mem_Icc.mp ha
    have hL : L ≤ lo := le_max_left _ _
    have hU : target - U ≤ lo := le_max_right _ _
    omega
  have hc : forbidden.card < candidates.card := by
    dsimp only [candidates]
    rw [Int.card_Icc]
    omega
  obtain ⟨a, ha, haf, hbf⟩ := integer_pair candidates forbidden target
    (fun a ha => by have := hmem a ha; omega) hc
  have h := hmem a ha
  exact ⟨a, haf, target - a, hbf, h.1, h.2.1, h.2.2, by omega⟩

theorem interval_cover (lower upper : ℕ → ℤ) (last : ℕ) (target : ℤ)
    (hfirst : target ≤ upper 0) (hlast : lower last ≤ target)
    (hstep : ∀ i < last, lower i ≤ upper (i + 1) + 1) :
    ∃ i ≤ last, lower i ≤ target ∧ target ≤ upper i := by
  have hex : ∃ i, lower i ≤ target := ⟨last, hlast⟩
  let i := Nat.find hex
  have hi : lower i ≤ target := Nat.find_spec hex
  have hilast : i ≤ last := Nat.find_min' hex hlast
  refine ⟨i, hilast, hi, ?_⟩
  by_cases hi0 : i = 0
  · simpa only [hi0] using hfirst
  · have hprev : ¬lower (i - 1) ≤ target := Nat.find_min hex (by omega)
    have hnext := hstep (i - 1) (by omega)
    have heq : i - 1 + 1 = i := by omega
    rw [heq] at hnext
    omega

theorem window_overlap (E E' L U U' holes holes' count bound : ℤ)
    (hE : E' = E + L - U') (hspan : U - L + 1 = count + holes)
    (hgap : U + 1 ≤ U') (hh : holes ≤ bound) (hh' : holes' ≤ bound)
    (hcount : 3 * bound + 2 ≤ count) :
    E + 2 * L + 2 * holes + 1 ≤ E' + 2 * U' - 2 * holes' - 1 := by
  omega

theorem padded_window_overlap (E E' L U U' holes holes' count bound gap : ℤ)
    (hE : E' = E + L - U') (hspan : count ≤ U - L + 1)
    (hgap : U + 1 ≤ U') (hh : holes ≤ bound) (hh' : holes' ≤ bound)
    (hcount : 4 * bound + 2 * gap ≤ count) :
    E + 2 * L + 2 * holes + gap ≤ E' + 2 * U' - 2 * holes' - gap := by
  omega

theorem separated_early_density (n k r count : ℤ)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hk : n ≤ 3 * k + 2)
    (hstage : r ≤ n - 86)
    (hcount : 2 * count = (n - r) * (n + r + 1) + 4) :
    64 * (2 * r - 2 * k - 1) + 32 ≤ count := by
  have hp : 0 ≤ (n - r - 86) * (n + r + 171) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

theorem separated_late_density (n r count holes : ℤ)
    (hn : 1000 ≤ n) (hr : r ≤ n - 1) (hcount : n + r ≤ count)
    (hholes : 15 * holes ≤ count + 2720) :
    3 * holes + 2 ≤ count - r + 2 := by
  omega

theorem late_holes_bound (count holes old new : ℤ)
    (hholes : holes ≤ old + new)
    (hold : 16 * old ≤ count + holes + 30) (hnew : new ≤ 168) :
    15 * holes ≤ count + 2720 := by
  omega

theorem block_count (marks : Finset ℕ) (L U : ℕ) (hLU : L ≤ U)
    (hmem : ∀ x ∈ marks, L ≤ x ∧ x ≤ U)
    (hinj : Set.InjOn (fun x : ℕ => x / 16) marks) :
    16 * marks.card ≤ U + 1 - L + 30 := by
  have hsub : marks.image (fun x => x / 16) ⊆ Finset.Icc (L / 16) (U / 16) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have h := hmem v hv
    apply Finset.mem_Icc.mpr
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj, Nat.card_Icc] at hc
  omega

theorem early_density (n k r count : ℤ)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hk : n ≤ 3 * k + 2)
    (hstage : r ≤ n - 4)
    (hcount : 2 * count = (n - r) * (n + r + 1) + 4) :
    3 * (2 * r - 2 * k - 1) + 2 ≤ count := by
  have hp : 0 ≤ (n - r - 4) * (n + r + 9) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

theorem ceiling_sandwich (h total target lower upper : ℤ) (hh : 0 < h)
    (hceil₁ : 2 * (target - 1) * h < total)
    (hceil₂ : total ≤ 2 * target * h)
    (hlower : 2 * h * lower ≤ total) (hupper : total ≤ 2 * h * upper) :
    lower ≤ target ∧ target ≤ upper := by
  have hpos : 0 < 2 * h := by omega
  have hlo : lower * (2 * h) ≤ target * (2 * h) := by nlinarith
  have hup : (target - 1) * (2 * h) < upper * (2 * h) := by nlinarith
  have h₁ := (mul_le_mul_iff_left₀ hpos).mp hlo
  have h₂ := (mul_lt_mul_iff_left₀ hpos).mp hup
  omega

theorem parameter_bounds (k n m h target : ℤ) (hk : 1 ≤ k)
    (hn : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2)
    (hm : 2 * m = n * (n + 1) - k * (k + 1)) (hh : h = n - k)
    (hceil₁ : 2 * (target - 1) * h < m * (m + 1))
    (hceil₂ : m * (m + 1) ≤ 2 * target * h) :
    4 * k ^ 3 ≤ target ∧
      4 * k ^ 2 ≤ (k + 1) * (n + k + 1) * (n + k + 2) - 4 * target := by
  have hk0 : 0 ≤ k := by omega
  rcases hn with hn | hn | hn
  · subst n
    have hm' : m = 4 * k ^ 2 + k := by nlinarith
    have hh' : h = 2 * k := by omega
    let upper := 4 * k ^ 3 + 2 * k ^ 2 + 2 * k + 1
    have hlo : 2 * h * (4 * k ^ 3) ≤ m * (m + 1) := by
      rw [hm', hh']
      have hp : 0 ≤ (4 * k ^ 2 + k) * (4 * k ^ 2 + k + 1) -
          2 * (2 * k) * (4 * k ^ 3) := by ring_nf; positivity
      linarith
    have hup : m * (m + 1) ≤ 2 * h * upper := by
      rw [hm', hh']
      dsimp only [upper]
      nlinarith [sq_nonneg k]
    obtain ⟨hloS, hupS⟩ := ceiling_sandwich h (m * (m + 1)) target
      (4 * k ^ 3) upper (by omega) hceil₁ hceil₂ hlo hup
    refine ⟨hloS, ?_⟩
    dsimp only [upper] at hupS
    nlinarith [sq_nonneg k]
  · subst n
    have hm' : m = 4 * k ^ 2 + 4 * k + 1 := by nlinarith
    have hh' : h = 2 * k + 1 := by omega
    let upper := 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1
    have hlo : 2 * h * (4 * k ^ 3) ≤ m * (m + 1) := by
      rw [hm', hh']
      have hp : 0 ≤ (4 * k ^ 2 + 4 * k + 1) * (4 * k ^ 2 + 4 * k + 2) -
          2 * (2 * k + 1) * (4 * k ^ 3) := by ring_nf; positivity
      linarith
    have hup : m * (m + 1) ≤ 2 * h * upper := by
      rw [hm', hh']
      dsimp only [upper]
      nlinarith
    obtain ⟨hloS, hupS⟩ := ceiling_sandwich h (m * (m + 1)) target
      (4 * k ^ 3) upper (by omega) hceil₁ hceil₂ hlo hup
    refine ⟨hloS, ?_⟩
    dsimp only [upper] at hupS
    nlinarith [sq_nonneg k]
  · subst n
    have hm' : m = 4 * k ^ 2 + 7 * k + 3 := by nlinarith
    have hh' : h = 2 * k + 2 := by omega
    let upper := 4 * k ^ 3 + 10 * k ^ 2 + 10 * k + 3
    have hlo : 2 * h * (4 * k ^ 3) ≤ m * (m + 1) := by
      rw [hm', hh']
      have hp : 0 ≤ (4 * k ^ 2 + 7 * k + 3) * (4 * k ^ 2 + 7 * k + 4) -
          2 * (2 * k + 2) * (4 * k ^ 3) := by ring_nf; positivity
      linarith
    have hup : m * (m + 1) ≤ 2 * h * upper := by
      rw [hm', hh']
      dsimp only [upper]
      nlinarith [sq_nonneg k]
    obtain ⟨hloS, hupS⟩ := ceiling_sandwich h (m * (m + 1)) target
      (4 * k ^ 3) upper (by omega) hceil₁ hceil₂ hlo hup
    refine ⟨hloS, ?_⟩
    dsimp only [upper] at hupS
    nlinarith

theorem stage_margins (k n r target : ℤ) (hk : 16 ≤ k)
    (hnlo : 3 * k ≤ n) (hnhi : n ≤ 3 * k + 2)
    (hrlo : k + 1 ≤ r) (hrhi : r ≤ n - 1)
    (htarget : 4 * k ^ 3 ≤ target)
    (hbase : 4 * k ^ 2 ≤ (k + 1) * (n + k + 1) * (n + k + 2) - 4 * target) :
    2 * (2 * r - 2 * k - 1) * (n + r) ≤ target ∧
    8 * (2 * r - 2 * k - 1) * (n + r) ≤
      r * (n + r) * (n + r + 1) - 4 * target := by
  let t := r - k - 1
  have ht : 0 ≤ t := by dsimp only [t]; omega
  have hk0 : 0 ≤ k := by omega
  have hkk : 16 * k ≤ k ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ k - 16 by omega) hk0]
  have hk3 : 16 * k ^ 2 ≤ k ^ 3 := by
    nlinarith only [mul_nonneg (show 0 ≤ k - 16 by omega) (sq_nonneg k)]
  have hprod : 16 * k ^ 2 ≤ (n + r) * (n + r + 1) := by
    nlinarith only [mul_nonneg (show 0 ≤ n + r - 4 * k by omega)
      (show 0 ≤ n + r + 4 * k by omega), show 0 ≤ n + r by omega]
  have hpos : 0 ≤ (k + 1) * (2 * n + r + k + 2) :=
    mul_nonneg (by omega) (by omega)
  have hinc := mul_le_mul_of_nonneg_left (show 16 * k ^ 2 ≤
      (n + r) * (n + r + 1) + (k + 1) * (2 * n + r + k + 2) by omega) ht
  have hid : r * (n + r) * (n + r + 1) -
      (k + 1) * (n + k + 1) * (n + k + 2) =
      t * ((n + r) * (n + r + 1) + (k + 1) * (2 * n + r + k + 2)) := by
    dsimp only [t]
    ring
  have hgap : 4 * k ^ 2 + 16 * k ^ 2 * t ≤
      r * (n + r) * (n + r + 1) - 4 * target := by
    nlinarith only [hbase, hinc, hid]
  have hcoef₁ : 48 * k + 32 ≤ 4 * k ^ 2 := by nlinarith only [hkk, hk]
  have hcoef₂ : 96 * k + 64 ≤ 16 * k ^ 2 := by nlinarith only [hkk, hk]
  have hcoarse : 8 * (2 * t + 1) * (6 * k + 4) ≤
      r * (n + r) * (n + r + 1) - 4 * target := by
    nlinarith only [hgap, hcoef₁, mul_nonneg ht (sub_nonneg.mpr hcoef₂)]
  have hH : 0 ≤ 2 * r - 2 * k - 1 := by omega
  have hHhi : 2 * r - 2 * k - 1 ≤ 4 * k + 1 := by omega
  have hnr : n + r ≤ 6 * k + 4 := by omega
  have hmul := mul_le_mul hHhi hnr (show 0 ≤ n + r by omega) (by omega)
  constructor
  · nlinarith only [htarget, hk3, hkk, hk, hmul]
  · have hp := mul_nonneg hH (sub_nonneg.mpr hnr)
    dsimp only [t] at hcoarse
    nlinarith only [hcoarse, hp]

theorem stage_margins_twentyfour (k n r target : ℤ) (hk : 320 ≤ k)
    (hnlo : 3 * k ≤ n) (hnhi : n ≤ 3 * k + 2)
    (hrlo : k + 1 ≤ r) (hrhi : r ≤ n - 1)
    (htarget : 4 * k ^ 3 ≤ target)
    (hbase : 4 * k ^ 2 ≤ (k + 1) * (n + k + 1) * (n + k + 2) - 4 * target) :
    2 * 24 * (2 * r - 2 * k - 1) * (n + r) ≤ target ∧
    8 * 24 * (2 * r - 2 * k - 1) * (n + r) ≤
      r * (n + r) * (n + r + 1) - 4 * target := by
  let t := r - k - 1
  have ht : 0 ≤ t := by dsimp only [t]; omega
  have hk0 : 0 ≤ k := by omega
  have hkk : 320 * k ≤ k ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ k - 320 by omega) hk0]
  have hk3 : 320 * k ^ 2 ≤ k ^ 3 := by
    nlinarith only [mul_nonneg (show 0 ≤ k - 320 by omega) (sq_nonneg k)]
  have hprod : 16 * k ^ 2 ≤ (n + r) * (n + r + 1) := by
    nlinarith only [mul_nonneg (show 0 ≤ n + r - 4 * k by omega)
      (show 0 ≤ n + r + 4 * k by omega), show 0 ≤ n + r by omega]
  have hpos : 0 ≤ (k + 1) * (2 * n + r + k + 2) :=
    mul_nonneg (by omega) (by omega)
  have hinc := mul_le_mul_of_nonneg_left (show 16 * k ^ 2 ≤
      (n + r) * (n + r + 1) + (k + 1) * (2 * n + r + k + 2) by omega) ht
  have hid : r * (n + r) * (n + r + 1) -
      (k + 1) * (n + k + 1) * (n + k + 2) =
      t * ((n + r) * (n + r + 1) + (k + 1) * (2 * n + r + k + 2)) := by
    dsimp only [t]
    ring
  have hgap : 4 * k ^ 2 + 16 * k ^ 2 * t ≤
      r * (n + r) * (n + r + 1) - 4 * target := by
    nlinarith only [hbase, hinc, hid]
  have hcoef₁ : 1152 * k + 768 ≤ 4 * k ^ 2 := by nlinarith only [hkk, hk]
  have hcoef₂ : 2304 * k + 1536 ≤ 16 * k ^ 2 := by nlinarith only [hkk, hk]
  have hcoarse : 8 * 24 * (2 * t + 1) * (6 * k + 4) ≤
      r * (n + r) * (n + r + 1) - 4 * target := by
    nlinarith only [hgap, hcoef₁, mul_nonneg ht (sub_nonneg.mpr hcoef₂)]
  have hH : 0 ≤ 2 * r - 2 * k - 1 := by omega
  have hHhi : 2 * r - 2 * k - 1 ≤ 4 * k + 1 := by omega
  have hnr : n + r ≤ 6 * k + 4 := by omega
  have hmul := mul_le_mul hHhi hnr (show 0 ≤ n + r by omega) (by omega)
  constructor
  · nlinarith only [htarget, hk3, hkk, hk, hmul]
  · have hp := mul_nonneg hH (sub_nonneg.mpr hnr)
    dsimp only [t] at hcoarse
    nlinarith only [hcoarse, hp]

theorem split_exists (available : Finset ℤ) (E L U : ℕ → ℤ)
    (last : ℕ) (target count bound : ℤ)
    (hspan : ∀ i ≤ last, U i - L i + 1 = count +
      ((Finset.Icc (L i) (U i) \ available).card : ℤ))
    (hholes : ∀ i ≤ last,
      ((Finset.Icc (L i) (U i) \ available).card : ℤ) ≤ bound)
    (hE : ∀ i < last, E (i + 1) = E i + L i - U (i + 1))
    (hgap : ∀ i < last, U i + 1 ≤ U (i + 1))
    (hcount : 3 * bound + 2 ≤ count)
    (hfirst : target ≤ E 0 + 2 * U 0 -
      2 * ((Finset.Icc (L 0) (U 0) \ available).card : ℤ) - 1)
    (hlast : E last + 2 * L last +
      2 * ((Finset.Icc (L last) (U last) \ available).card : ℤ) + 1 ≤ target) :
    ∃ i ≤ last, ∃ a ∈ available, ∃ b ∈ available,
      L i ≤ a ∧ a < b ∧ b ≤ U i ∧ E i + a + b = target := by
  let holes := fun i => ((Finset.Icc (L i) (U i) \ available).card : ℤ)
  let lower := fun i => E i + 2 * L i + 2 * holes i + 1
  let upper := fun i => E i + 2 * U i - 2 * holes i - 1
  have hstep : ∀ i < last, lower i ≤ upper (i + 1) + 1 := by
    intro i hi
    have hle := window_overlap (E i) (E (i + 1)) (L i) (U i) (U (i + 1))
      (holes i) (holes (i + 1)) count bound (hE i hi) (hspan i (by omega))
      (hgap i hi) (hholes i (by omega)) (hholes (i + 1) (by omega)) hcount
    dsimp only [lower, upper]
    omega
  obtain ⟨i, hi, hlo, hup⟩ := interval_cover lower upper last target hfirst hlast hstep
  dsimp only [lower, upper, holes] at hlo hup
  obtain ⟨a, ha, b, hb, hab⟩ := safe_pair available (L i) (U i) (target - E i)
    (by omega) (by omega)
  refine ⟨i, hi, a, ha, b, hb, hab.1, hab.2.1, hab.2.2.1, ?_⟩
  omega

theorem separated_split_exists (forbidden : Finset ℤ) (E L U : ℕ → ℤ)
    (last : ℕ) (target count gap : ℤ) (hgap : 1 ≤ gap)
    (hspan : ∀ i ≤ last, count ≤ U i - L i + 1)
    (hE : ∀ i < last, E (i + 1) = E i + L i - U (i + 1))
    (hU : ∀ i < last, U i + 1 ≤ U (i + 1))
    (hcount : 4 * (forbidden.card : ℤ) + 2 * gap ≤ count)
    (hfirst : target ≤ E 0 + 2 * U 0 - 2 * (forbidden.card : ℤ) - gap)
    (hlast : E last + 2 * L last + 2 * (forbidden.card : ℤ) + gap ≤ target) :
    ∃ i ≤ last, ∃ a ∉ forbidden, ∃ b ∉ forbidden,
      L i ≤ a ∧ a + gap ≤ b ∧ b ≤ U i ∧ E i + a + b = target := by
  let lower := fun i => E i + 2 * L i + 2 * (forbidden.card : ℤ) + gap
  let upper := fun i => E i + 2 * U i - 2 * (forbidden.card : ℤ) - gap
  have hstep : ∀ i < last, lower i ≤ upper (i + 1) + 1 := by
    intro i hi
    have hle := padded_window_overlap (E i) (E (i + 1)) (L i) (U i) (U (i + 1))
      forbidden.card forbidden.card count forbidden.card gap (hE i hi)
      (hspan i (by omega)) (hU i hi) (by omega) (by omega) hcount
    dsimp only [lower, upper]
    omega
  obtain ⟨i, hi, hlo, hup⟩ := interval_cover lower upper last target hfirst hlast hstep
  dsimp only [lower, upper] at hlo hup
  obtain ⟨a, ha, b, hb, hab⟩ := separated_pair forbidden (L i) (U i) (target - E i)
    gap hgap (by omega) (by omega)
  refine ⟨i, hi, a, ha, b, hb, hab.1, hab.2.1, hab.2.2.1, ?_⟩
  omega

theorem endpoint_margins (n r target allowance bottom top : ℤ)
    (hr : r ≤ n - 1) (hnr : 0 < n + r) (ha : 0 ≤ allowance)
    (hS : allowance * (n + r) ≤ target)
    (hG : 4 * allowance * (n + r) ≤ r * (n + r) * (n + r + 1) - 4 * target)
    (hbottom : (n - r) * target ≤ (n + r) * (target - bottom))
    (htop : (n - r) * (r * (n + r) * (n + r + 1) - 4 * target) ≤
      4 * (n + r) * (top - target)) :
    bottom + allowance ≤ target ∧ target + allowance ≤ top := by
  have hS0 : 0 ≤ target := le_trans (mul_nonneg ha hnr.le) hS
  have hG0 : 0 ≤ r * (n + r) * (n + r + 1) - 4 * target :=
    le_trans (mul_nonneg (by omega) hnr.le) hG
  have h₁ : (n + r) * (bottom + allowance) ≤ (n + r) * target := by
    nlinarith only [hbottom, hS,
      mul_nonneg (show 0 ≤ n - r - 1 by omega) hS0]
  have h₂ : (4 * (n + r)) * (target + allowance) ≤ (4 * (n + r)) * top := by
    nlinarith only [htop, hG,
      mul_nonneg (show 0 ≤ n - r - 1 by omega) hG0]
  exact ⟨(mul_le_mul_iff_right₀ hnr).mp h₁,
    (mul_le_mul_iff_right₀ (show 0 < 4 * (n + r) by omega)).mp h₂⟩

theorem early_stage_split (forbidden : Finset ℤ) (E L U : ℕ → ℤ)
    (last : ℕ) (n k m h r target count bottom top : ℤ)
    (hn : 1000 ≤ n)
    (hk : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2)
    (hm : 2 * m = n * (n + 1) - k * (k + 1)) (hh : h = n - k)
    (hceil₁ : 2 * (target - 1) * h < m * (m + 1))
    (hceil₂ : m * (m + 1) ≤ 2 * target * h)
    (hrlo : k + 1 ≤ r) (hrhi : r ≤ n - 86)
    (hcount : 2 * count = (n - r) * (n + r + 1) + 4)
    (hF : (forbidden.card : ℤ) ≤ 16 * (2 * r - 2 * k - 1))
    (hspan : ∀ i ≤ last, count ≤ U i - L i + 1)
    (hE : ∀ i < last, E (i + 1) = E i + L i - U (i + 1))
    (hU : ∀ i < last, U i + 1 ≤ U (i + 1))
    (hbottom : (n - r) * target ≤ (n + r) * (target - bottom))
    (htop : (n - r) * (r * (n + r) * (n + r + 1) - 4 * target) ≤
      4 * (n + r) * (top - target))
    (hbottomEnd : E last + 2 * L last + 1 ≤ bottom)
    (htopEnd : top ≤ E 0 + 2 * U 0 - 1) :
    ∃ i ≤ last, ∃ a ∉ forbidden, ∃ b ∉ forbidden,
      L i ≤ a ∧ a + 16 ≤ b ∧ b ≤ U i ∧ E i + a + b = target := by
  have hkbound : 320 ≤ k := by rcases hk with hk | hk | hk <;> omega
  have hnlo : 3 * k ≤ n := by rcases hk with hk | hk | hk <;> omega
  have hnhi : n ≤ 3 * k + 2 := by rcases hk with hk | hk | hk <;> omega
  obtain ⟨hS, hbase⟩ := parameter_bounds k n m h target (by omega) hk hm hh hceil₁ hceil₂
  obtain ⟨hSm, hGm⟩ := stage_margins_twentyfour k n r target hkbound hnlo hnhi hrlo
    (by omega) hS hbase
  obtain ⟨hB, hT⟩ := endpoint_margins n r target (48 * (2 * r - 2 * k - 1)) bottom top
    (by omega) (by omega) (by omega) (by nlinarith only [hSm])
    (by nlinarith only [hGm]) hbottom htop
  have hd := separated_early_density n k r count (by omega) (by omega) hnhi hrhi hcount
  apply separated_split_exists forbidden E L U last target count 16 (by omega)
    hspan hE hU
  · omega
  · omega
  · omega

theorem late_stage_split (available : Finset ℤ) (E L U : ℕ → ℤ)
    (last : ℕ) (n k m h r target count totalCount holes old new bottom top : ℤ)
    (hn : 1000 ≤ n)
    (hk : n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2)
    (hm : 2 * m = n * (n + 1) - k * (k + 1)) (hh : h = n - k)
    (hceil₁ : 2 * (target - 1) * h < m * (m + 1))
    (hceil₂ : m * (m + 1) ≤ 2 * target * h)
    (hrlo : k + 1 ≤ r) (hrhi : r ≤ n - 1)
    (hN : n + r ≤ totalCount) (hcount : count = totalCount - r + 2)
    (hJ : holes ≤ 2 * r - 2 * k - 1)
    (hcoverage : holes ≤ old + new)
    (hblocks : 16 * old ≤ totalCount + holes + 30) (hnew : new ≤ 168)
    (hspan : ∀ i ≤ last, U i - L i + 1 = count +
      ((Finset.Icc (L i) (U i) \ available).card : ℤ))
    (hholes : ∀ i ≤ last,
      ((Finset.Icc (L i) (U i) \ available).card : ℤ) ≤ holes)
    (hE : ∀ i < last, E (i + 1) = E i + L i - U (i + 1))
    (hU : ∀ i < last, U i + 1 ≤ U (i + 1))
    (hbottom : (n - r) * target ≤ (n + r) * (target - bottom))
    (htop : (n - r) * (r * (n + r) * (n + r + 1) - 4 * target) ≤
      4 * (n + r) * (top - target))
    (hbottomEnd : E last + 2 * L last + 1 ≤ bottom)
    (htopEnd : top ≤ E 0 + 2 * U 0 - 1) :
    ∃ i ≤ last, ∃ a ∈ available, ∃ b ∈ available,
      L i ≤ a ∧ a < b ∧ b ≤ U i ∧ E i + a + b = target := by
  have hkbound : 320 ≤ k := by rcases hk with hk | hk | hk <;> omega
  have hnlo : 3 * k ≤ n := by rcases hk with hk | hk | hk <;> omega
  have hnhi : n ≤ 3 * k + 2 := by rcases hk with hk | hk | hk <;> omega
  obtain ⟨hS, hbase⟩ := parameter_bounds k n m h target (by omega) hk hm hh hceil₁ hceil₂
  obtain ⟨hSm, hGm⟩ := stage_margins_twentyfour k n r target hkbound hnlo hnhi hrlo
    hrhi hS hbase
  obtain ⟨hB, hT⟩ := endpoint_margins n r target (48 * (2 * r - 2 * k - 1)) bottom top
    hrhi (by omega) (by omega) (by nlinarith only [hSm])
    (by nlinarith only [hGm]) hbottom htop
  have hH := late_holes_bound totalCount holes old new hcoverage hblocks hnew
  have hd := separated_late_density n r totalCount holes hn hrhi hN hH
  apply split_exists available E L U last target count holes hspan hholes hE hU
  · omega
  · have hF := hholes 0 (by omega)
    omega
  · have hF := hholes last (by omega)
    omega

theorem row_from_pair (available fixed : Finset ℤ) (L U target a b : ℤ)
    (hsub : fixed ⊆ available)
    (houtside : ∀ x ∈ fixed, x < L ∨ U < x)
    (ha : a ∈ available) (hb : b ∈ available)
    (hLa : L ≤ a) (hab : a < b) (hbU : b ≤ U)
    (hsum : (∑ x ∈ fixed, x) + a + b = target) :
    ∃ row ⊆ available, row.card = fixed.card + 2 ∧ (∑ x ∈ row, x) = target := by
  classical
  have hanot : a ∉ fixed := by
    intro h
    have := houtside a h
    omega
  have hbnot : b ∉ fixed := by
    intro h
    have := houtside b h
    omega
  have hab' : a ≠ b := by omega
  have hainsert : a ∉ insert b fixed := by
    simpa only [Finset.mem_insert, not_or] using (And.intro hab' hanot)
  refine ⟨insert a (insert b fixed),
    Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr ⟨hb, hsub⟩⟩, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hainsert, Finset.card_insert_of_notMem hbnot]
  · rw [Finset.sum_insert hainsert, Finset.sum_insert hbnot]
    omega

theorem remainder_invariants (available row : Finset ℤ) (N r : ℕ) (q target : ℤ)
    (hsub : row ⊆ available) (hcard : available.card = N) (hrow : row.card = r)
    (hsum : (∑ x ∈ available, x) = q * target)
    (hrowsum : (∑ x ∈ row, x) = target) :
    (available \ row).card = N - r ∧
      (∑ x ∈ available \ row, x) = (q - 1) * target := by
  constructor
  · rw [Finset.card_sdiff_of_subset hsub, hcard, hrow]
  · have h := Finset.sum_sdiff (f := fun x : ℤ => x) hsub
    nlinarith only [h, hsum, hrowsum]

theorem holes_after_row (available fixed marks : Finset ℤ)
    (oldL oldU L U a b : ℤ)
    (hL : oldL ≤ L) (hU : U ≤ oldU)
    (hholes : ∀ x, oldL ≤ x → x ≤ oldU → x ∉ available → x ∈ marks)
    (houtside : ∀ x ∈ fixed, x < L ∨ U < x) :
    ∀ x, L ≤ x → x ≤ U → x ∉ available \ (fixed ∪ {a, b}) →
      x ∈ insert a (insert b marks) := by
  classical
  intro x hxL hxU hgone
  by_cases hxA : x ∈ available
  · by_cases hxa : x = a
    · subst x
      simp
    · by_cases hxb : x = b
      · subst x
        simp
      · have hxfix : x ∉ fixed := by
          intro h
          have := houtside x h
          omega
        have hxnew : x ∈ available \ (fixed ∪ {a, b}) := by
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨hxA, by tauto⟩
        exact (hgone hxnew).elim
  · have hxmark := hholes x (by omega) (by omega) hxA
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxmark)

theorem coarse_invariants_do_not_force_split :
    let available := Finset.Icc (13 : ℤ) 24 ∪ Finset.Icc 39 53
    available.card = 27 ∧
    (∑ x ∈ available, x) = 912 ∧
    (Finset.Icc (13 : ℤ) 53 \ available).card = 14 ∧
    ∀ l : ℤ, 0 ≤ l → l ≤ 11 →
      ∀ a ∈ available, ∀ b ∈ available,
        13 + l ≤ a → a < b → b ≤ 42 + l →
        (528 - 30 * l) + a + b ≠ 456 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro l hl hl' a ha b hb hLa hab hbU heq
  simp only [Finset.mem_union, Finset.mem_Icc] at ha hb
  omega

end HonakerGeneral


namespace HonakerExtremes

open scoped BigOperators

theorem separated_sums (s t : Finset ℕ) (f : ℕ → ℤ)
    (h : ∀ i ∈ s, ∀ j ∈ t, f i ≤ f j) :
    (t.card : ℤ) * (∑ i ∈ s, f i) ≤ (s.card : ℤ) * (∑ j ∈ t, f j) := by
  have hs := Finset.sum_le_sum (s := s) fun i hi =>
    Finset.sum_le_sum (s := t) fun j hj => h i hi j hj
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  rw [← Finset.mul_sum] at hs
  exact hs

theorem rank_separation (f : ℕ → ℤ) (N : ℕ)
    (hstep : ∀ i, i + 1 < N → f i < f (i + 1)) :
    ∀ i j, i ≤ j → j < N → f i + (j : ℤ) ≤ f j + (i : ℤ) := by
  intro i j
  induction j with
  | zero =>
    intro hi hj
    have : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    intro hi hj
    by_cases heq : i = j + 1
    · subst i
      omega
    · have hp := ih (by omega) (by omega)
      have hn := hstep j hj
      omega

theorem twice_rank_sum (N : ℕ) :
    2 * (∑ i ∈ Finset.range N, (i : ℤ)) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith only [ih]

theorem prefix_moment (f : ℕ → ℤ) (N r : ℕ) (hr : r ≤ N)
    (hstep : ∀ i, i + 1 < N → f i < f (i + 1)) :
    2 * (N : ℤ) * (∑ i ∈ Finset.range r, f i) ≤
      2 * (r : ℤ) * (∑ i ∈ Finset.range N, f i) -
        (r : ℤ) * ((N : ℤ) - r) * N := by
  let g := fun i => f i - (i : ℤ)
  have hsep : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Ico r N, g i ≤ g j := by
    intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_Ico.mp hj
    have h := rank_separation f N hstep i j (by omega) hj'.2
    dsimp only [g]
    omega
  have hcross := separated_sums (Finset.range r) (Finset.Ico r N) g hsep
  simp only [Finset.card_range, Nat.card_Ico] at hcross
  rw [Nat.cast_sub hr] at hcross
  have hsplit := Finset.sum_range_add_sum_Ico g hr
  have hsplitmul := congrArg (fun x : ℤ => (r : ℤ) * x) hsplit
  have hmean : (N : ℤ) * (∑ i ∈ Finset.range r, g i) ≤
      (r : ℤ) * (∑ i ∈ Finset.range N, g i) := by
    nlinarith only [hcross, hsplitmul]
  dsimp only [g] at hmean
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hmean
  have hR := congrArg (fun x : ℤ => (N : ℤ) * x) (twice_rank_sum r)
  have hN := congrArg (fun x : ℤ => (r : ℤ) * x) (twice_rank_sum N)
  nlinarith only [hmean, hR, hN]

theorem suffix_moment (f : ℕ → ℤ) (N r : ℕ) (hr : r ≤ N)
    (hstep : ∀ i, i + 1 < N → f i < f (i + 1)) :
    2 * (r : ℤ) * (∑ i ∈ Finset.range N, f i) +
        (r : ℤ) * ((N : ℤ) - r) * N ≤
      2 * (N : ℤ) * (∑ i ∈ Finset.Ico (N - r) N, f i) := by
  have hp := prefix_moment f N (N - r) (by omega) hstep
  rw [Nat.cast_sub hr] at hp
  have hsplit := Finset.sum_range_add_sum_Ico f (show N - r ≤ N by omega)
  have hmul := congrArg (fun x : ℤ => 2 * (N : ℤ) * x) hsplit
  nlinarith only [hp, hmul]

theorem normalized_extreme_bounds (n r target bottom top : ℚ)
    (hr : 0 ≤ r) (hrn : r < n)
    (hbottom :
      2 * ((n - r + 1) * (n + r) / 2) * bottom ≤
        2 * r * (n - r + 1) * target -
          r * ((n - r + 1) * (n + r) / 2 - r) * ((n - r + 1) * (n + r) / 2))
    (htop :
      2 * r * (n - r + 1) * target +
          r * ((n - r + 1) * (n + r) / 2 - r) * ((n - r + 1) * (n + r) / 2) ≤
        2 * ((n - r + 1) * (n + r) / 2) * top) :
    (n - r) * target ≤ (n + r) * (target - bottom) ∧
      (n - r) * (r * (n + r) * (n + r + 1) - 4 * target) ≤
        4 * (n + r) * (top - target) := by
  let q := n - r + 1
  let N := q * (n + r) / 2
  have hq : 0 < q := by dsimp only [q]; linarith
  have hnr : 0 ≤ n + r := by linarith
  have hN : 0 ≤ N := div_nonneg (mul_nonneg hq.le hnr) (by norm_num)
  have hNr : 0 ≤ N - r := by
    have hp := mul_nonneg (show 0 ≤ n - r by linarith) (show 0 ≤ n + r + 1 by linarith)
    dsimp only [N, q]
    nlinarith only [hp]
  have hterm : 0 ≤ r * (N - r) * N := mul_nonneg (mul_nonneg hr hNr) hN
  have hbottom' : 2 * N * bottom ≤ 2 * r * q * target := by
    change 2 * N * bottom ≤ 2 * r * q * target - r * (N - r) * N at hbottom
    linarith
  have hfact₁ : 2 * r * q * target - 2 * N * bottom =
      q * ((n + r) * (target - bottom) - (n - r) * target) := by
    dsimp only [N, q]
    ring
  have hp₁ : 0 ≤ q * ((n + r) * (target - bottom) - (n - r) * target) := by
    rw [← hfact₁]
    linarith only [hbottom']
  have hlo := (mul_le_mul_iff_right₀ hq).mp
    (show q * 0 ≤ q * ((n + r) * (target - bottom) - (n - r) * target) by simpa using hp₁)
  have hfact₂ : 2 * N * top - (2 * r * q * target + r * (N - r) * N) =
      q / 4 * (4 * (n + r) * (top - target) -
        (n - r) * (r * (n + r) * (n + r + 1) - 4 * target)) := by
    dsimp only [N, q]
    ring
  have hp₂ : 0 ≤ q / 4 * (4 * (n + r) * (top - target) -
        (n - r) * (r * (n + r) * (n + r + 1) - 4 * target)) := by
    rw [← hfact₂]
    change 2 * r * q * target + r * (N - r) * N ≤ 2 * N * top at htop
    linarith only [htop]
  have hup := (mul_le_mul_iff_right₀ (show 0 < q / 4 by linarith)).mp
    (show q / 4 * 0 ≤ q / 4 * (4 * (n + r) * (top - target) -
      (n - r) * (r * (n + r) * (n + r + 1) - 4 * target)) by simpa using hp₂)
  exact ⟨by linarith only [hlo], by linarith only [hup]⟩

end HonakerExtremes


namespace HonakerBlocks

open scoped BigOperators

def blocked (marks : Finset ℕ) : Finset ℕ :=
  marks.biUnion fun m => Finset.Ico (16 * (m / 16)) (16 * (m / 16) + 16)

theorem blocked_card (marks : Finset ℕ) : (blocked marks).card ≤ 16 * marks.card := by
  have h := Finset.card_biUnion_le (s := marks)
    (t := fun m => Finset.Ico (16 * (m / 16)) (16 * (m / 16) + 16))
  simpa [blocked, Nat.card_Ico, nsmul_eq_mul, Nat.mul_comm] using h

theorem blocked_mem (marks : Finset ℕ) (x : ℕ) :
    x ∈ blocked marks ↔ ∃ m ∈ marks, x / 16 = m / 16 := by
  simp only [blocked, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨m, hm, h₁, h₂⟩
    exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, by omega, by omega⟩

theorem fresh_marks (marks : Finset ℕ) (a b : ℕ)
    (hinj : Set.InjOn (fun x : ℕ => x / 16) marks)
    (ha : a ∉ blocked marks) (hb : b ∉ blocked marks) (hab : a + 16 ≤ b) :
    Set.InjOn (fun x : ℕ => x / 16) (↑(insert a (insert b marks) : Finset ℕ) : Set ℕ) := by
  have hna : ∀ x ∈ marks, a / 16 ≠ x / 16 := by
    intro x hx h
    exact ha ((blocked_mem marks a).mpr ⟨x, hx, h⟩)
  have hnb : ∀ x ∈ marks, b / 16 ≠ x / 16 := by
    intro x hx h
    exact hb ((blocked_mem marks b).mpr ⟨x, hx, h⟩)
  intro x hx y hy hxy
  change x / 16 = y / 16 at hxy
  change x ∈ insert a (insert b marks) at hx
  change y ∈ insert a (insert b marks) at hy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | rfl | hx
  · rcases hy with rfl | rfl | hy
    · rfl
    · omega
    · exact (hna y hy hxy).elim
  · rcases hy with rfl | rfl | hy
    · omega
    · rfl
    · exact (hnb y hy hxy).elim
  · rcases hy with rfl | rfl | hy
    · exact (hna x hx hxy.symm).elim
    · exact (hnb x hx hxy.symm).elim
    · exact hinj hx hy hxy

end HonakerBlocks


namespace HonakerGeometry

open scoped BigOperators

noncomputable def value (A : Finset ℤ) (i : ℕ) : ℤ :=
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0

theorem value_mem (A : Finset ℤ) (i : ℕ) (hi : i < A.card) : value A i ∈ A := by
  simp only [value, dif_pos hi]
  exact A.orderEmbOfFin_mem rfl ⟨i, hi⟩

theorem value_lt (A : Finset ℤ) {i j : ℕ} (hij : i < j) (hj : j < A.card) :
    value A i < value A j := by
  have hi : i < A.card := by omega
  simp only [value, dif_pos hi, dif_pos hj]
  exact (A.orderEmbOfFin rfl).strictMono hij

theorem value_inj (A : Finset ℤ) {i j : ℕ} (hi : i < A.card) (hj : j < A.card)
    (h : value A i = value A j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := value_lt A hlt hj
    omega
  · have := value_lt A hgt hi
    omega

theorem value_le (A : Finset ℤ) {i j : ℕ} (hij : i ≤ j) (hj : j < A.card) :
    value A i ≤ value A j := by
  by_cases h : i = j
  · rw [h]
  · exact (value_lt A (by omega) hj).le

theorem value_range (A : Finset ℤ) (x : ℤ) :
    x ∈ A ↔ ∃ i < A.card, value A i = x := by
  constructor
  · intro hx
    have hx' : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, hi⟩ := hx'
    refine ⟨i.val, i.isLt, ?_⟩
    simpa only [value, dif_pos i.isLt] using hi
  · rintro ⟨i, hi, rfl⟩
    exact value_mem A i hi

noncomputable def segment (A : Finset ℤ) (lo hi : ℕ) : Finset ℤ :=
  (Finset.Ico lo hi).image (value A)

theorem segment_sub (A : Finset ℤ) (lo hi : ℕ) (hh : hi ≤ A.card) :
    segment A lo hi ⊆ A := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact value_mem A i (by have := Finset.mem_Ico.mp hi; omega)

theorem segment_card (A : Finset ℤ) (lo hi : ℕ) (hh : hi ≤ A.card) :
    (segment A lo hi).card = hi - lo := by
  dsimp only [segment]
  rw [Finset.card_image_iff.mpr, Nat.card_Ico]
  intro i hi j hj heq
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  exact value_inj A (by omega) (by omega) heq

theorem segment_sum (A : Finset ℤ) (lo hi : ℕ) (hh : hi ≤ A.card) :
    (∑ x ∈ segment A lo hi, x) = ∑ i ∈ Finset.Ico lo hi, value A i := by
  dsimp only [segment]
  apply Finset.sum_image
  intro i hi j hj heq
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  exact value_inj A (by omega) (by omega) heq

theorem segment_all (A : Finset ℤ) : segment A 0 A.card = A := by
  ext x
  simp only [segment, Finset.mem_image, Finset.mem_Ico, zero_le, true_and]
  exact (value_range A x).symm

theorem segment_interval (A : Finset ℤ) (lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi < A.card) :
    segment A lo (hi + 1) = A ∩ Finset.Icc (value A lo) (value A hi) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    have hi'' := Finset.mem_Ico.mp hi'
    refine Finset.mem_inter.mpr ⟨value_mem A i (by omega), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · by_cases heq : lo = i
      · rw [heq]
      · exact (value_lt A (by omega) (by omega)).le
    · by_cases heq : i = hi
      · rw [heq]
      · exact (value_lt A (by omega) hhi).le
  · intro hx
    obtain ⟨hxA, hxIcc⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp hxIcc
    obtain ⟨i, hiBound, rfl⟩ := (value_range A x).mp hxA
    have hil : lo ≤ i := by
      by_contra h
      have := value_lt A (show i < lo by omega) (by omega)
      omega
    have hih : i ≤ hi := by
      by_contra h
      have := value_lt A (show hi < i by omega) hiBound
      omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hil, by omega⟩, rfl⟩

theorem segment_disjoint (A : Finset ℤ) (a b c d : ℕ) (hbc : b ≤ c)
    (hd : d ≤ A.card) : Disjoint (segment A a b) (segment A c d) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  have h := value_inj A (by omega) (by omega) heq
  omega

noncomputable def fixed (A : Finset ℤ) (r l : ℕ) : Finset ℤ :=
  segment A 0 l ∪ segment A (A.card - r + 2 + l) A.card

noncomputable def E (A : Finset ℤ) (r l : ℕ) : ℤ :=
  (∑ i ∈ Finset.range l, value A i) +
    ∑ i ∈ Finset.Ico (A.card - r + 2 + l) A.card, value A i

noncomputable def L (A : Finset ℤ) (l : ℕ) : ℤ := value A l

noncomputable def U (A : Finset ℤ) (r l : ℕ) : ℤ := value A (A.card - r + 1 + l)

theorem fixed_sub (A : Finset ℤ) (r l : ℕ) (hr : r ≤ A.card) (hl : l ≤ r - 2) :
    fixed A r l ⊆ A := by
  exact Finset.union_subset (segment_sub A 0 l (by omega)) (segment_sub A _ _ le_rfl)

theorem fixed_card (A : Finset ℤ) (r l : ℕ) (hr₂ : 2 ≤ r) (hr : r ≤ A.card)
    (hl : l ≤ r - 2) : (fixed A r l).card = r - 2 := by
  dsimp only [fixed]
  rw [Finset.card_union_of_disjoint (segment_disjoint A 0 l (A.card - r + 2 + l)
    A.card (by omega) le_rfl), segment_card A 0 l (by omega),
    segment_card A _ _ le_rfl]
  omega

theorem fixed_sum (A : Finset ℤ) (r l : ℕ) (hr : r ≤ A.card) (hl : l ≤ r - 2) :
    (∑ x ∈ fixed A r l, x) = E A r l := by
  dsimp only [fixed, E]
  rw [Finset.sum_union (segment_disjoint A 0 l (A.card - r + 2 + l) A.card
    (by omega) le_rfl), segment_sum A 0 l (by omega), segment_sum A _ _ le_rfl]
  rw [Nat.Ico_zero_eq_range]

theorem fixed_outside (A : Finset ℤ) (r l : ℕ) (hr₂ : 2 ≤ r) (hr : r ≤ A.card)
    (hl : l ≤ r - 2) : ∀ x ∈ fixed A r l, x < L A l ∨ U A r l < x := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_Ico.mp hi
    exact Or.inl (value_lt A (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_Ico.mp hi
    exact Or.inr (value_lt A (by omega) hi'.2)

theorem not_fixed_bounds (A : Finset ℤ) (r l : ℕ) (hr₂ : 2 ≤ r) (hr : r ≤ A.card)
    (hl : l ≤ r - 2) (x : ℤ) (hx : x ∈ A) (hnot : x ∉ fixed A r l) :
    L A l ≤ x ∧ x ≤ U A r l := by
  obtain ⟨i, hi, rfl⟩ := (value_range A x).mp hx
  have hil : l ≤ i := by
    by_contra h
    apply hnot
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  have hih : i < A.card - r + 2 + l := by
    by_contra h
    apply hnot
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, hi⟩, rfl⟩
  exact ⟨value_le A hil hi, value_le A (by omega) (by omega)⟩

theorem E_step (A : Finset ℤ) (r l : ℕ) (hr : r ≤ A.card) (hl : l < r - 2) :
    E A r (l + 1) = E A r l + L A l - U A r (l + 1) := by
  have hcut := Finset.sum_Ico_consecutive (value A)
    (show A.card - r + 2 + l ≤ A.card - r + 2 + l + 1 by omega)
    (show A.card - r + 2 + l + 1 ≤ A.card by omega)
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at hcut
  dsimp only [E, L, U]
  rw [Finset.sum_range_succ]
  have hidx₁ : A.card - r + 2 + (l + 1) = A.card - r + 2 + l + 1 := by omega
  have hidx₂ : A.card - r + 1 + (l + 1) = A.card - r + 2 + l := by omega
  rw [hidx₁, hidx₂]
  omega

theorem U_step (A : Finset ℤ) (r l : ℕ) (hr : r ≤ A.card) (hl : l < r - 2) :
    U A r l + 1 ≤ U A r (l + 1) := by
  have h := value_lt A
    (show A.card - r + 1 + l < A.card - r + 1 + (l + 1) by omega)
    (show A.card - r + 1 + (l + 1) < A.card by omega)
  exact h

theorem split_span (A : Finset ℤ) (r l : ℕ) (hr₂ : 2 ≤ r) (hr : r ≤ A.card)
    (hl : l ≤ r - 2) : U A r l - L A l + 1 = (A.card : ℤ) - r + 2 +
      ((Finset.Icc (L A l) (U A r l) \ A).card : ℤ) := by
  have hi : A.card - r + 1 + l < A.card := by omega
  have hseg := segment_interval A l (A.card - r + 1 + l) (by omega) hi
  have hc := segment_card A l (A.card - r + 1 + l + 1) (by omega)
  rw [hseg] at hc
  have hrel := Finset.card_sdiff_add_card_inter (Finset.Icc (L A l) (U A r l)) A
  change ((Finset.Icc (L A l) (U A r l)) \ A).card +
    ((Finset.Icc (L A l) (U A r l)) ∩ A).card =
    (Finset.Icc (L A l) (U A r l)).card at hrel
  have hc' : (A ∩ Finset.Icc (L A l) (U A r l)).card = A.card - r + 2 := by
    change (A ∩ Finset.Icc (value A l) (value A (A.card - r + 1 + l))).card = _
    omega
  rw [Finset.inter_comm, hc'] at hrel
  have hLU : L A l ≤ U A r l := value_le A (by omega) hi
  have hIcc := Int.card_Icc_of_le (L A l) (U A r l) (show L A l ≤ U A r l + 1 by omega)
  have hrel' := congrArg (fun x : ℕ => (x : ℤ)) hrel
  push_cast [Nat.cast_sub hr] at hrel'
  omega

theorem sum_two_heads (f : ℕ → ℤ) (a b : ℕ) (hab : a + 2 ≤ b) :
    (∑ i ∈ Finset.Ico a b, f i) = f a + f (a + 1) + ∑ i ∈ Finset.Ico (a + 2) b, f i := by
  have h₁ := Finset.sum_Ico_consecutive f (show a ≤ a + 1 by omega) (show a + 1 ≤ b by omega)
  have h₂ := Finset.sum_Ico_consecutive f (show a + 1 ≤ a + 2 by omega) hab
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at h₁ h₂
  omega

theorem extreme_ends (A : Finset ℤ) (r : ℕ) (hr₂ : 2 ≤ r) (hr : r ≤ A.card) :
    E A r (r - 2) + 2 * L A (r - 2) + 1 ≤ (∑ i ∈ Finset.range r, value A i) ∧
      (∑ i ∈ Finset.Ico (A.card - r) A.card, value A i) ≤ E A r 0 + 2 * U A r 0 - 1 := by
  have hbot := value_lt A (show r - 2 < r - 1 by omega) (show r - 1 < A.card by omega)
  have htop := value_lt A (show A.card - r < A.card - r + 1 by omega)
    (show A.card - r + 1 < A.card by omega)
  have htails := sum_two_heads (value A) (A.card - r) A.card (by omega)
  have hlast : A.card - r + 2 + (r - 2) = A.card := by omega
  have hr' : r - 2 + 1 + 1 = r := by omega
  have hsum := Finset.sum_range_succ (value A) (r - 2 + 1)
  rw [hr'] at hsum
  have hsum' := Finset.sum_range_succ (value A) (r - 2)
  have hr'' : r - 2 + 1 = r - 1 := by omega
  rw [hr''] at hsum
  dsimp only [E, L, U]
  rw [hlast]
  simp only [Finset.Ico_self, Finset.sum_empty, Finset.range_zero, zero_add, add_zero] at *
  rw [hr''] at hsum'
  omega

theorem sum_all (A : Finset ℤ) :
    (∑ i ∈ Finset.range A.card, value A i) = ∑ x ∈ A, x := by
  have h := segment_sum A 0 A.card le_rfl
  rw [segment_all, Nat.Ico_zero_eq_range] at h
  exact h.symm

theorem moment_bounds (A : Finset ℤ) (n r : ℕ) (target : ℤ)
    (hrn : r < n) (hr : r ≤ A.card)
    (hcard : 2 * (A.card : ℤ) = ((n : ℤ) - r + 1) * (n + r))
    (hsum : (∑ x ∈ A, x) = ((n : ℤ) - r + 1) * target) :
    ((n : ℤ) - r) * target ≤ ((n : ℤ) + r) *
      (target - ∑ i ∈ Finset.range r, value A i) ∧
    ((n : ℤ) - r) * ((r : ℤ) * (n + r) * (n + r + 1) - 4 * target) ≤
      4 * ((n : ℤ) + r) * ((∑ i ∈ Finset.Ico (A.card - r) A.card, value A i) - target) := by
  have hstep : ∀ i, i + 1 < A.card → value A i < value A (i + 1) :=
    fun i hi => value_lt A (by omega) hi
  have hbot := HonakerExtremes.prefix_moment (value A) A.card r hr hstep
  have htop := HonakerExtremes.suffix_moment (value A) A.card r hr hstep
  rw [sum_all, hsum] at hbot htop
  simp only [← mul_assoc] at hbot htop
  have hcq : (A.card : ℚ) = ((n : ℚ) - r + 1) * (n + r) / 2 := by
    have hc : 2 * (A.card : ℚ) = ((n : ℚ) - r + 1) * (n + r) := by exact_mod_cast hcard
    linarith
  have hbq : 2 * (A.card : ℚ) * ((∑ i ∈ Finset.range r, value A i) : ℤ) ≤
      2 * (r : ℚ) * ((n : ℚ) - r + 1) * target -
        (r : ℚ) * ((A.card : ℚ) - r) * A.card := by exact_mod_cast hbot
  have htq : 2 * (r : ℚ) * ((n : ℚ) - r + 1) * target +
      (r : ℚ) * ((A.card : ℚ) - r) * A.card ≤
        2 * (A.card : ℚ) * ((∑ i ∈ Finset.Ico (A.card - r) A.card, value A i) : ℤ) := by
    exact_mod_cast htop
  rw [hcq] at hbq htq
  have h := HonakerExtremes.normalized_extreme_bounds (n : ℚ) r target
    ((∑ i ∈ Finset.range r, value A i) : ℤ)
    ((∑ i ∈ Finset.Ico (A.card - r) A.card, value A i) : ℤ)
    (by positivity) (by exact_mod_cast hrn) hbq htq
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

end HonakerGeometry


namespace HonakerIntBlocks

open scoped BigOperators

noncomputable def blocked (marks : Finset ℤ) : Finset ℤ :=
  marks.biUnion fun m => Finset.Icc (16 * (m / 16)) (16 * (m / 16) + 15)

theorem block_card (m : ℤ) :
    (Finset.Icc (16 * (m / 16)) (16 * (m / 16) + 15)).card = 16 := by
  rw [Int.card_Icc]
  omega

theorem blocked_card (marks : Finset ℤ) : (blocked marks).card ≤ 16 * marks.card := by
  have h := Finset.card_biUnion_le (s := marks)
    (t := fun m => Finset.Icc (16 * (m / 16)) (16 * (m / 16) + 15))
  simp only [block_card, Finset.sum_const] at h
  simpa [blocked, nsmul_eq_mul, Nat.mul_comm] using h

theorem blocked_mem (marks : Finset ℤ) (x : ℤ) :
    x ∈ blocked marks ↔ ∃ m ∈ marks, x / 16 = m / 16 := by
  simp only [blocked, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨m, hm, h₁, h₂⟩
    exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, by omega, by omega⟩

theorem marks_sub_blocked (marks : Finset ℤ) : marks ⊆ blocked marks := by
  intro x hx
  exact (blocked_mem marks x).mpr ⟨x, hx, rfl⟩

theorem fresh_marks (marks : Finset ℤ) (a b : ℤ)
    (hinj : Set.InjOn (fun x : ℤ => x / 16) marks)
    (ha : a ∉ blocked marks) (hb : b ∉ blocked marks) (hab : a + 16 ≤ b) :
    Set.InjOn (fun x : ℤ => x / 16) (↑(insert a (insert b marks) : Finset ℤ) : Set ℤ) := by
  have hna : ∀ x ∈ marks, a / 16 ≠ x / 16 := by
    intro x hx h
    exact ha ((blocked_mem marks a).mpr ⟨x, hx, h⟩)
  have hnb : ∀ x ∈ marks, b / 16 ≠ x / 16 := by
    intro x hx h
    exact hb ((blocked_mem marks b).mpr ⟨x, hx, h⟩)
  intro x hx y hy hxy
  change x / 16 = y / 16 at hxy
  change x ∈ insert a (insert b marks) at hx
  change y ∈ insert a (insert b marks) at hy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | rfl | hx
  · rcases hy with rfl | rfl | hy
    · rfl
    · omega
    · exact (hna y hy hxy).elim
  · rcases hy with rfl | rfl | hy
    · omega
    · rfl
    · exact (hnb y hy hxy).elim
  · rcases hy with rfl | rfl | hy
    · exact (hna x hx hxy.symm).elim
    · exact (hnb x hx hxy.symm).elim
    · exact hinj hx hy hxy

theorem block_count (marks : Finset ℤ) (L U : ℤ) (hLU : L ≤ U)
    (hmem : ∀ x ∈ marks, L ≤ x ∧ x ≤ U)
    (hinj : Set.InjOn (fun x : ℤ => x / 16) marks) :
    16 * (marks.card : ℤ) ≤ U - L + 31 := by
  have hsub : marks.image (fun x => x / 16) ⊆ Finset.Icc (L / 16) (U / 16) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have h := hmem v hv
    apply Finset.mem_Icc.mpr
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj] at hc
  have hc' : (marks.card : ℤ) ≤ (Finset.Icc (L / 16) (U / 16)).card := by exact_mod_cast hc
  have hIcc := Int.card_Icc_of_le (L / 16) (U / 16) (by omega)
  omega

end HonakerIntBlocks


namespace HonakerInduction

open scoped BigOperators
open HonakerGeometry

structure Parameters (n k M : ℕ) (target : ℤ) : Prop where
  large : 1000 ≤ n
  residue : (n : ℤ) = 3 * k ∨ (n : ℤ) = 3 * k + 1 ∨ (n : ℤ) = 3 * k + 2
  mass : 2 * (M : ℤ) = (n : ℤ) * (n + 1) - (k : ℤ) * (k + 1)
  ceilLow : 2 * (target - 1) * ((n : ℤ) - k) < (M : ℤ) * (M + 1)
  ceilHigh : (M : ℤ) * (M + 1) ≤ 2 * target * ((n : ℤ) - k)

structure State (n k M r : ℕ) (target : ℤ) where
  available : Finset ℤ
  low : ℤ
  high : ℤ
  old : Finset ℤ
  fresh : Finset ℤ
  bounds : ∀ x ∈ available, 1 ≤ x ∧ x ≤ (M : ℤ) + 1
  ordered : low ≤ high
  enclosure : ∀ x ∈ available, low ≤ x ∧ x ≤ high
  coverage : ∀ x, low ≤ x → x ≤ high → x ∉ available → x ∈ old ∪ fresh
  count : 2 * (available.card : ℤ) = ((n : ℤ) - r + 1) * (n + r)
  total : (∑ x ∈ available, x) = ((n : ℤ) - r + 1) * target
  marks : ((old ∪ fresh).card : ℤ) ≤ 2 * (r : ℤ) - 2 * k - 1
  separated : Set.InjOn (fun x : ℤ => x / 16) old
  recent : (fresh.card : ℤ) ≤ 2 * max ((r : ℤ) - n + 85) 0

theorem state_card_large {n k M r : ℕ} {target : ℤ} (s : State n k M r target)
    (hrn : r < n) : (n : ℤ) + r ≤ s.available.card := by
  have hp : 0 ≤ ((n : ℤ) - r - 1) * ((n : ℤ) + r) :=
    mul_nonneg (by omega) (by positivity)
  nlinarith only [s.count, hp]

theorem state_row_card {n k M r : ℕ} {target : ℤ} (s : State n k M r target)
    (hrn : r < n) : r ≤ s.available.card := by
  have h := state_card_large s hrn
  omega

theorem holes_subset {n k M r : ℕ} {target : ℤ} (s : State n k M r target) :
    Finset.Icc s.low s.high \ s.available ⊆ s.old ∪ s.fresh := by
  intro x hx
  obtain ⟨hxI, hxA⟩ := Finset.mem_sdiff.mp hx
  have hxB := Finset.mem_Icc.mp hxI
  exact s.coverage x hxB.1 hxB.2 hxA

theorem holes_budget {n k M r : ℕ} {target : ℤ} (s : State n k M r target) :
    ((Finset.Icc s.low s.high \ s.available).card : ℤ) ≤ 2 * (r : ℤ) - 2 * k - 1 := by
  have h := Finset.card_le_card (holes_subset s)
  have h' : ((Finset.Icc s.low s.high \ s.available).card : ℤ) ≤ (s.old ∪ s.fresh).card := by
    exact_mod_cast h
  exact h'.trans s.marks

theorem enclosing_span {n k M r : ℕ} {target : ℤ} (s : State n k M r target) :
    s.high - s.low + 1 = (s.available.card : ℤ) +
      ((Finset.Icc s.low s.high \ s.available).card : ℤ) := by
  have hsub : s.available ⊆ Finset.Icc s.low s.high := by
    intro x hx
    exact Finset.mem_Icc.mpr (s.enclosure x hx)
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  have hI := Int.card_Icc_of_le s.low s.high (by have := s.ordered; omega)
  push_cast at h'
  omega

theorem split_enclosure {n k M r : ℕ} {target : ℤ} (s : State n k M r target)
    (hr₂ : 2 ≤ r) (hrn : r < n) (l : ℕ) (hl : l ≤ r - 2) :
    s.low ≤ L s.available l ∧ U s.available r l ≤ s.high := by
  have hr := state_row_card s hrn
  have hL := s.enclosure (value s.available l) (value_mem s.available l (by omega))
  have hU := s.enclosure (value s.available (s.available.card - r + 1 + l))
    (value_mem s.available _ (by omega))
  exact ⟨hL.1, hU.2⟩

theorem local_holes {n k M r : ℕ} {target : ℤ} (s : State n k M r target)
    (hr₂ : 2 ≤ r) (hrn : r < n) (l : ℕ) (hl : l ≤ r - 2) :
    ((Finset.Icc (L s.available l) (U s.available r l) \ s.available).card : ℤ) ≤
      (Finset.Icc s.low s.high \ s.available).card := by
  have hb := split_enclosure s hr₂ hrn l hl
  have hs : Finset.Icc (L s.available l) (U s.available r l) \ s.available ⊆
      Finset.Icc s.low s.high \ s.available := by
    intro x hx
    obtain ⟨hxI, hxA⟩ := Finset.mem_sdiff.mp hx
    have hxB := Finset.mem_Icc.mp hxI
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxA⟩
  exact_mod_cast Finset.card_le_card hs

theorem late_old_count {n k M r : ℕ} {target : ℤ} (s : State n k M r target) :
    16 * ((s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high).card : ℤ) ≤
      (s.available.card : ℤ) + (Finset.Icc s.low s.high \ s.available).card + 30 := by
  have h := HonakerIntBlocks.block_count (s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high)
    s.low s.high s.ordered (by intro x hx; exact (Finset.mem_filter.mp hx).2)
    (by
      intro x hx y hy hxy
      exact s.separated (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
  have hs := enclosing_span s
  omega

theorem late_coverage_count {n k M r : ℕ} {target : ℤ} (s : State n k M r target) :
    ((Finset.Icc s.low s.high \ s.available).card : ℤ) ≤
      (s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high).card + (s.fresh.card : ℤ) := by
  have hsub : Finset.Icc s.low s.high \ s.available ⊆
      (s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high) ∪ s.fresh := by
    intro x hx
    obtain ⟨hxI, hxA⟩ := Finset.mem_sdiff.mp hx
    have hxB := Finset.mem_Icc.mp hxI
    have h := s.coverage x hxB.1 hxB.2 hxA
    rcases Finset.mem_union.mp h with ho | hn
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho, hxB⟩)
    · exact Finset.mem_union_right _ hn
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high) s.fresh
  have h : (Finset.Icc s.low s.high \ s.available).card ≤
      (s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high).card + s.fresh.card := by omega
  exact_mod_cast h

theorem stage_choice {n k M r : ℕ} {target : ℤ} (p : Parameters n k M target)
    (s : State n k M r target) (hrlo : k + 1 ≤ r) (hrn : r < n) :
    ∃ l ≤ r - 2, ∃ a ∈ s.available, ∃ b ∈ s.available,
      L s.available l ≤ a ∧ a < b ∧ b ≤ U s.available r l ∧
      E s.available r l + a + b = target ∧
      (r ≤ n - 86 → a ∉ HonakerIntBlocks.blocked s.old ∧
        b ∉ HonakerIntBlocks.blocked s.old ∧ a + 16 ≤ b) := by
  have hk : 320 ≤ k := by
    have hn := p.large
    rcases p.residue with h | h | h <;> omega
  have hr₂ : 2 ≤ r := by omega
  have hr := state_row_card s hrn
  let A := s.available
  let C : ℤ := (A.card : ℤ) - r + 2
  let bottom := ∑ i ∈ Finset.range r, value A i
  let top := ∑ i ∈ Finset.Ico (A.card - r) A.card, value A i
  have hmom := moment_bounds A n r target hrn hr s.count s.total
  have hends := extreme_ends A r hr₂ hr
  have hE : ∀ i < r - 2, E A r (i + 1) = E A r i + L A i - U A r (i + 1) :=
    fun i hi => E_step A r i hr hi
  have hU : ∀ i < r - 2, U A r i + 1 ≤ U A r (i + 1) :=
    fun i hi => U_step A r i hr hi
  by_cases hphase : r ≤ n - 86
  · have hnew : s.fresh = ∅ := by
      have hn := p.large
      have h := s.recent
      apply Finset.card_eq_zero.mp
      omega
    let F := HonakerIntBlocks.blocked s.old
    have hbudget : (s.old.card : ℤ) ≤ 2 * (r : ℤ) - 2 * k - 1 := by
      simpa only [hnew, Finset.union_empty] using s.marks
    have hFcard : (F.card : ℤ) ≤ 16 * (s.old.card : ℤ) := by
      exact_mod_cast HonakerIntBlocks.blocked_card s.old
    have hF : (F.card : ℤ) ≤ 16 * (2 * (r : ℤ) - 2 * k - 1) := by omega
    have hcount : 2 * C = ((n : ℤ) - r) * (n + r + 1) + 4 := by
      dsimp only [C, A]
      nlinarith only [s.count]
    have hspan : ∀ i ≤ r - 2, C ≤ U A r i - L A i + 1 := by
      intro i hi
      have h := split_span A r i hr₂ hr hi
      have hpos : (0 : ℤ) ≤ (Finset.Icc (L A i) (U A r i) \ A).card := by positivity
      dsimp only [C]
      omega
    obtain ⟨l, hl, a, ha, b, hb, hv⟩ := HonakerGeneral.early_stage_split F
      (E A r) (L A) (U A r) (r - 2) n k M ((n : ℤ) - k) r target C bottom top
      (by exact_mod_cast p.large) p.residue p.mass rfl p.ceilLow p.ceilHigh
      (by exact_mod_cast hrlo) (by have := p.large; omega) hcount hF hspan hE hU
      hmom.1 hmom.2 hends.1 hends.2
    have he := split_enclosure s hr₂ hrn l hl
    change s.low ≤ L A l ∧ U A r l ≤ s.high at he
    have haa : a ∈ A := by
      by_contra hx
      have hm := s.coverage a (by omega) (by omega) hx
      have ho : a ∈ s.old := by simpa only [hnew, Finset.union_empty] using hm
      exact ha (HonakerIntBlocks.marks_sub_blocked s.old ho)
    have hba : b ∈ A := by
      by_contra hx
      have hm := s.coverage b (by omega) (by omega) hx
      have ho : b ∈ s.old := by simpa only [hnew, Finset.union_empty] using hm
      exact hb (HonakerIntBlocks.marks_sub_blocked s.old ho)
    refine ⟨l, hl, a, haa, b, hba, hv.1, by omega, hv.2.2.1, hv.2.2.2, ?_⟩
    intro _
    exact ⟨ha, hb, hv.2.1⟩
  · let H : ℤ := (Finset.Icc s.low s.high \ A).card
    let O : ℤ := (s.old.filter fun x => s.low ≤ x ∧ x ≤ s.high).card
    have hnew : (s.fresh.card : ℤ) ≤ 168 := by
      have h := s.recent
      omega
    have hspan : ∀ i ≤ r - 2, U A r i - L A i + 1 = C +
        ((Finset.Icc (L A i) (U A r i) \ A).card : ℤ) := by
      intro i hi
      exact split_span A r i hr₂ hr hi
    obtain ⟨l, hl, a, ha, b, hb, hv⟩ := HonakerGeneral.late_stage_split A
      (E A r) (L A) (U A r) (r - 2) n k M ((n : ℤ) - k) r target C A.card H O
      s.fresh.card bottom top (by exact_mod_cast p.large) p.residue p.mass rfl p.ceilLow
      p.ceilHigh (by exact_mod_cast hrlo) (by omega) (state_card_large s hrn) rfl
      (holes_budget s) (late_coverage_count s) (late_old_count s) hnew hspan
      (fun i hi => local_holes s hr₂ hrn i hi) hE hU hmom.1 hmom.2 hends.1 hends.2
    refine ⟨l, hl, a, ha, b, hb, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, ?_⟩
    intro hearly
    exact (hphase hearly).elim

set_option maxHeartbeats 2000000 in
theorem state_step {n k M r : ℕ} {target : ℤ} (p : Parameters n k M target)
    (s : State n k M r target) (hrlo : k + 1 ≤ r) (hrn : r < n) :
    ∃ row ⊆ s.available, row.card = r ∧ (∑ x ∈ row, x) = target ∧
      ∃ next : State n k M (r + 1) target, next.available = s.available \ row := by
  classical
  obtain ⟨l, hl, a, ha, b, hb, hLa, hab, hbU, hsum, hearly⟩ := stage_choice p s hrlo hrn
  have hk : 320 ≤ k := by
    have hn := p.large
    rcases p.residue with h | h | h <;> omega
  have hr₂ : 2 ≤ r := by omega
  have hr := state_row_card s hrn
  let fixed := HonakerGeometry.fixed s.available r l
  let row := insert a (insert b fixed)
  let old := if r ≤ n - 86 then insert a (insert b s.old) else s.old
  let fresh := if r ≤ n - 86 then s.fresh else insert a (insert b s.fresh)
  have hout := fixed_outside s.available r l hr₂ hr hl
  have hanot : a ∉ fixed := by
    intro h
    have := hout a h
    omega

  have hbnot : b ∉ fixed := by
    intro h
    have := hout b h
    omega
  have hainsert : a ∉ insert b fixed := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, hanot⟩
  have hrowSub : row ⊆ s.available :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
      ⟨hb, fixed_sub s.available r l hr hl⟩⟩
  have hrowCard : row.card = r := by
    dsimp only [row]
    rw [Finset.card_insert_of_notMem hainsert, Finset.card_insert_of_notMem hbnot,
      fixed_card s.available r l hr₂ hr hl]
    omega
  have hrowSum : (∑ x ∈ row, x) = target := by
    dsimp only [row]
    rw [Finset.sum_insert hainsert, Finset.sum_insert hbnot, fixed_sum s.available r l hr hl]
    omega
  have hrowEq : row = fixed ∪ {a, b} := by
    ext x
    simp only [row, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    simp only [or_assoc, or_comm]
  have hmarkEq : old ∪ fresh = insert a (insert b (s.old ∪ s.fresh)) := by
    dsimp only [old, fresh]
    split_ifs <;> simp only [Finset.insert_union, Finset.union_insert]
  have hmarkCard : ((old ∪ fresh).card : ℤ) ≤ ((s.old ∪ s.fresh).card : ℤ) + 2 := by
    rw [hmarkEq]
    have h₁ := Finset.card_insert_le b (s.old ∪ s.fresh)
    have h₂ := Finset.card_insert_le a (insert b (s.old ∪ s.fresh))
    have h : (insert a (insert b (s.old ∪ s.fresh))).card ≤ (s.old ∪ s.fresh).card + 2 := by omega
    exact_mod_cast h
  have hinj : Set.InjOn (fun x : ℤ => x / 16) old := by
    dsimp only [old]
    split_ifs with hp
    · exact HonakerIntBlocks.fresh_marks s.old a b s.separated
        (hearly hp).1 (hearly hp).2.1 (hearly hp).2.2
    · exact s.separated
  have hfresh : (fresh.card : ℤ) ≤ 2 * max (((r + 1 : ℕ) : ℤ) - n + 85) 0 := by
    have hs := s.recent
    have hn := p.large
    dsimp only [fresh]
    split_ifs with hp
    · omega
    · have h₁ := Finset.card_insert_le b s.fresh
      have h₂ := Finset.card_insert_le a (insert b s.fresh)
      omega
  have hE := split_enclosure s hr₂ hrn l hl
  have hcount := Finset.card_sdiff_add_card_eq_card hrowSub
  rw [hrowCard] at hcount
  have hcountZ := congrArg (fun x : ℕ => (x : ℤ)) hcount
  push_cast at hcountZ
  have htotal := Finset.sum_sdiff (f := fun x : ℤ => x) hrowSub
  rw [hrowSum, s.total] at htotal
  refine ⟨row, hrowSub, hrowCard, hrowSum,
    { available := s.available \ row
      low := L s.available l
      high := U s.available r l
      old := old
      fresh := fresh
      bounds := ?_
      ordered := by omega
      enclosure := ?_
      coverage := ?_
      count := ?_
      total := ?_
      marks := ?_
      separated := hinj
      recent := hfresh }, rfl⟩
  · intro x hx
    exact s.bounds x (Finset.mem_sdiff.mp hx).1
  · intro x hx
    have hxA := (Finset.mem_sdiff.mp hx).1
    have hxrow := (Finset.mem_sdiff.mp hx).2
    have hxfixed : x ∉ fixed := by
      intro h
      exact hxrow (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    exact not_fixed_bounds s.available r l hr₂ hr hl x hxA hxfixed
  · intro x hxL hxU hxnew
    rw [hmarkEq]
    apply HonakerGeneral.holes_after_row s.available fixed (s.old ∪ s.fresh)
      s.low s.high (L s.available l) (U s.available r l) a b hE.1 hE.2 s.coverage hout
      x hxL hxU
    simpa only [hrowEq] using hxnew
  · push_cast
    nlinarith only [s.count, hcountZ]
  · push_cast
    nlinarith only [htotal]
  · have hm := s.marks
    push_cast
    omega

theorem partition_from_state {n k M r : ℕ} {target : ℤ} (p : Parameters n k M target)
    (s : State n k M r target) (hrlo : k + 1 ≤ r) (hrn : r ≤ n) :
    ∃ rows : ℕ → Finset ℤ,
      (∀ j, r ≤ j → j ≤ n → rows j ⊆ s.available ∧ (rows j).card = j ∧
        (∑ x ∈ rows j, x) = target) ∧
      ∀ i j, r ≤ i → i ≤ n → r ≤ j → j ≤ n → i ≠ j → Disjoint (rows i) (rows j) := by
  classical
  by_cases hre : r = n
  · subst r
    have hcard : s.available.card = n := by
      have h := s.count
      have h' : (s.available.card : ℤ) = n := by nlinarith only [h]
      exact_mod_cast h'
    have hsum : (∑ x ∈ s.available, x) = target := by
      have h := s.total
      simpa using h
    refine ⟨fun _ => s.available, ?_, ?_⟩
    · intro j hj hjn
      have heq : j = n := by omega
      subst j
      exact ⟨Finset.Subset.refl _, hcard, hsum⟩
    · intro i j hi hin hj hjn hij
      omega
  · have hrlt : r < n := by omega
    obtain ⟨row, hsub, hcard, hsum, next, hnext⟩ := state_step p s hrlo hrlt
    obtain ⟨tail, htail, hdisj⟩ := partition_from_state p next (by omega) (by omega)
    have hrowDisj : ∀ j, r + 1 ≤ j → j ≤ n → Disjoint row (tail j) := by
      intro j hj hjn
      have ht := (htail j hj hjn).1
      rw [hnext] at ht
      apply Finset.disjoint_left.mpr
      intro x hxrow hxtail
      exact (Finset.mem_sdiff.mp (ht hxtail)).2 hxrow
    let rows := fun j => if j = r then row else tail j
    refine ⟨rows, ?_, ?_⟩
    · intro j hj hjn
      dsimp only [rows]
      by_cases heq : j = r
      · subst j
        rw [if_pos rfl]
        exact ⟨hsub, hcard, hsum⟩
      · rw [if_neg heq]
        have ht := htail j (by omega) hjn
        refine ⟨?_, ht.2⟩
        intro x hx
        have hx' := ht.1 hx
        rw [hnext] at hx'
        exact (Finset.mem_sdiff.mp hx').1
    · intro i j hi hin hj hjn hij
      dsimp only [rows]
      by_cases hieq : i = r
      · subst i
        rw [if_pos rfl, if_neg (Ne.symm hij)]
        exact hrowDisj j (by omega) hjn
      · rw [if_neg hieq]
        by_cases hjeq : j = r
        · subst j
          rw [if_pos rfl]
          exact (hrowDisj i (by omega) hin).symm
        · rw [if_neg hjeq]
          exact hdisj i j (by omega) hin (by omega) hjn hij
termination_by n - r
decreasing_by omega

theorem positive_interval_sum (N : ℕ) :
    2 * (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), x) = (N : ℤ) * (N + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have hI : Finset.Icc (1 : ℤ) ((N : ℤ) + 1) =
        insert ((N : ℤ) + 1) (Finset.Icc (1 : ℤ) (N : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (N : ℤ) + 1 ∉ Finset.Icc (1 : ℤ) (N : ℤ) := by
      simp only [Finset.mem_Icc, not_and]
      omega
    push_cast
    rw [hI, Finset.sum_insert hnot]
    nlinarith only [ih]

theorem initial_state {n k M : ℕ} {target : ℤ} (p : Parameters n k M target)
    (tm : ℤ) (htm : 2 * tm = (M : ℤ) * (M + 1)) :
    Nonempty (State n k M (k + 1) target) := by
  classical
  have hk : 320 ≤ k := by
    have hn := p.large
    rcases p.residue with h | h | h <;> omega
  have hnlo : 3 * (k : ℤ) ≤ n := by rcases p.residue with h | h | h <;> omega
  have hpositive : 0 < (n : ℤ) - k := by omega
  have hprod : 0 ≤ ((n : ℤ) - k) * ((n : ℤ) + k - 1) :=
    mul_nonneg (by omega) (by omega)
  have hmass : (n : ℤ) - k ≤ M := by nlinarith only [p.mass, hprod]
  let delta := ((n : ℤ) - k) * target - tm
  let d := (M : ℤ) + 1 - delta
  have hdelta : 0 ≤ delta ∧ delta < (n : ℤ) - k := by
    dsimp only [delta]
    constructor <;> nlinarith only [p.ceilLow, p.ceilHigh, htm]
  have hd : 1 ≤ d ∧ d ≤ (M : ℤ) + 1 := by dsimp only [d]; omega
  let I := Finset.Icc (1 : ℤ) ((M : ℤ) + 1)
  let A := I.erase d
  have hdI : d ∈ I := Finset.mem_Icc.mpr hd
  have hIcard := Int.card_Icc_of_le (1 : ℤ) ((M : ℤ) + 1) (by omega)
  have hcard := Finset.card_erase_add_one hdI
  have hcardZ := congrArg (fun x : ℕ => (x : ℤ)) hcard
  push_cast at hcardZ
  have hAcard : (A.card : ℤ) = M := by dsimp only [A, I]; dsimp only [I] at hcardZ; omega
  have hIsum := positive_interval_sum (M + 1)
  push_cast at hIsum
  have hAsum := Finset.sum_erase_add I (fun x : ℤ => x) hdI
  have hbounds : ∀ x ∈ A, 1 ≤ x ∧ x ≤ (M : ℤ) + 1 := by
    intro x hx
    exact Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2
  refine ⟨{ available := A
            low := 1
            high := (M : ℤ) + 1
            old := {d}
            fresh := ∅
            bounds := hbounds
            ordered := by omega
            enclosure := hbounds
            coverage := ?_
            count := ?_
            total := ?_
            marks := ?_
            separated := ?_
            recent := ?_ }⟩
  · intro x hxlo hxhi hxA
    have hxI : x ∈ I := Finset.mem_Icc.mpr ⟨hxlo, hxhi⟩
    have hxeq : x = d := by
      by_contra hne
      exact hxA (Finset.mem_erase.mpr ⟨hne, hxI⟩)
    simp only [Finset.union_empty, Finset.mem_singleton]
    exact hxeq
  · push_cast
    nlinarith only [p.mass, hAcard]
  · push_cast
    change (∑ x ∈ A, x) = ((n : ℤ) - (k + 1) + 1) * target
    change (∑ x ∈ A, x) + d = ∑ x ∈ I, x at hAsum
    change 2 * (∑ x ∈ I, x) = ((M : ℤ) + 1) * ((M : ℤ) + 1 + 1) at hIsum
    dsimp only [d, delta] at hAsum
    nlinarith only [hAsum, hIsum, htm]
  · simp only [Finset.union_empty, Finset.card_singleton]
    push_cast
    omega
  · intro x hx y hy _
    have hx' : x = d := Finset.mem_singleton.mp hx
    have hy' : y = d := Finset.mem_singleton.mp hy
    omega
  · simp only [Finset.card_empty, Nat.cast_zero]
    omega

theorem natify (A : Finset ℤ) (M target : ℕ)
    (hb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ (M : ℤ) + 1)
    (hs : (∑ x ∈ A, x) = (target : ℤ)) :
    (A.image Int.toNat).card = A.card ∧
      (∑ x ∈ A.image Int.toNat, x) = target ∧
      ∀ x ∈ A.image Int.toNat, 0 < x ∧ x ≤ M + 1 := by
  have hinj : Set.InjOn Int.toNat A := by
    intro x hx y hy hxy
    have hx' := hb x hx
    have hy' := hb y hy
    omega
  have hsum : (∑ x ∈ A.image Int.toNat, x) = ∑ x ∈ A, x.toNat :=
    Finset.sum_image hinj
  have hcast : (((∑ x ∈ A.image Int.toNat, x) : ℕ) : ℤ) = ∑ x ∈ A, x := by
    rw [hsum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have h := hb x hx
    omega
  refine ⟨Finset.card_image_iff.mpr hinj, ?_, ?_⟩
  · rw [hs] at hcast
    exact_mod_cast hcast
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have h := hb v hv
    omega

theorem natify_disjoint (A B : Finset ℤ)
    (hA : ∀ x ∈ A, 0 ≤ x) (hB : ∀ x ∈ B, 0 ≤ x) (hdisj : Disjoint A B) :
    Disjoint (A.image Int.toNat) (B.image Int.toNat) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
  have ha' := hA a ha
  have hb' := hB b hb
  have heq : a = b := by omega
  subst b
  exact Finset.disjoint_left.mp hdisj ha hb

theorem partition_for_parameters {n k M target : ℕ} (p : Parameters n k M (target : ℤ))
    (tm : ℤ) (htm : 2 * tm = (M : ℤ) * (M + 1)) :
    ∃ P : ℕ → Finset ℕ,
      (∀ i, k ≤ i → i < n → (P i).card = i + 1 ∧
        (∀ v ∈ P i, 0 < v ∧ v ≤ M + 1) ∧ (∑ v ∈ P i, v) = target) ∧
      ∀ i j, k ≤ i → i < n → k ≤ j → j < n → i ≠ j → Disjoint (P i) (P j) := by
  obtain ⟨s⟩ := initial_state p tm htm
  have hkn : k + 1 ≤ n := by
    have hn := p.large
    rcases p.residue with h | h | h <;> omega
  obtain ⟨rows, hrows, hdisj⟩ := partition_from_state p s le_rfl hkn
  let P := fun i => (rows (i + 1)).image Int.toNat
  refine ⟨P, ?_, ?_⟩
  · intro i hi hin
    have hrow := hrows (i + 1) (by omega) (by omega)
    have hb : ∀ x ∈ rows (i + 1), 1 ≤ x ∧ x ≤ (M : ℤ) + 1 :=
      fun x hx => s.bounds x (hrow.1 hx)
    have hnat := natify (rows (i + 1)) M target hb hrow.2.2
    exact ⟨hnat.1.trans hrow.2.1, hnat.2.2, hnat.2.1⟩
  · intro i j hi hin hj hjn hij
    have hri := hrows (i + 1) (by omega) (by omega)
    have hrj := hrows (j + 1) (by omega) (by omega)
    apply natify_disjoint (rows (i + 1)) (rows (j + 1))
    · intro x hx
      have h := (s.bounds x (hri.1 hx)).1
      omega
    · intro x hx
      have h := (s.bounds x (hrj.1 hx)).1
      omega
    · exact hdisj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)

end HonakerInduction


namespace HonakerDense

open scoped BigOperators

def triangle (n : ℕ) : ℕ := n * (n + 1) / 2

def Dense (n : ℕ) : Prop :=
  let k := n / 3
  let h := n - k
  let M := triangle n - triangle k
  let S := (triangle M + (h - 1)) / h
  ∃ P : ℕ → Finset ℕ,
    (∀ i, k ≤ i → i < n → (P i).card = i + 1 ∧
      (∀ v ∈ P i, 0 < v ∧ v ≤ M + 1) ∧ (∑ v ∈ P i, v) = S) ∧
    ∀ i j, k ≤ i → i < n → k ≤ j → j < n → i ≠ j → Disjoint (P i) (P j)

theorem triangle_identity (n : ℕ) : 2 * (triangle n : ℤ) = (n : ℤ) * (n + 1) := by
  have h := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  have h' : (triangle n : ℤ) * 2 = (n : ℤ) * (n + 1) := by exact_mod_cast h
  nlinarith only [h']

theorem ceiling_bounds (total h : ℕ) (hh : 0 < h) :
    total ≤ h * ((total + (h - 1)) / h) ∧ h * ((total + (h - 1)) / h) < total + h := by
  have hdiv := Nat.mod_add_div (total + (h - 1)) h
  have hmod := Nat.mod_lt (total + (h - 1)) hh
  omega

theorem large_dense (n : ℕ) (hn : 1000 ≤ n) : Dense n := by
  let k := n / 3
  let h := n - k
  let M := triangle n - triangle k
  let S := (triangle M + (h - 1)) / h
  have hkn : k ≤ n := by dsimp only [k]; omega
  have hh : 0 < h := by dsimp only [h, k]; omega
  have htkn : triangle k ≤ triangle n :=
    Nat.div_le_div_right (Nat.mul_le_mul hkn (by omega))
  have hM : (M : ℤ) = (triangle n : ℤ) - triangle k := by
    dsimp only [M]
    rw [Nat.cast_sub htkn]
  have hmass : 2 * (M : ℤ) = (n : ℤ) * (n + 1) - (k : ℤ) * (k + 1) := by
    nlinarith only [hM, triangle_identity n, triangle_identity k]
  have hceil := ceiling_bounds (triangle M) h hh
  have hceil₁ : (triangle M : ℤ) ≤ (h : ℤ) * S := by exact_mod_cast hceil.1
  have hceil₂ : (h : ℤ) * S < (triangle M : ℤ) + h := by exact_mod_cast hceil.2
  have hhcast : (h : ℤ) = (n : ℤ) - k := by dsimp only [h]; rw [Nat.cast_sub hkn]
  rw [hhcast] at hceil₁ hceil₂
  have p : HonakerInduction.Parameters n k M (S : ℤ) :=
    { large := hn
      residue := by dsimp only [k]; omega
      mass := hmass
      ceilLow := by nlinarith only [hceil₂, triangle_identity M]
      ceilHigh := by nlinarith only [hceil₁, triangle_identity M] }
  exact HonakerInduction.partition_for_parameters p (triangle M : ℤ) (triangle_identity M)

end HonakerDense



namespace HonakerFinite

open scoped BigOperators
open HonakerDense

theorem interval_total (low high : ℕ) (hlow : 1 ≤ low) (hhigh : low ≤ high) :
    (∑ x ∈ Finset.Icc low high, x) = triangle high - triangle (low - 1) := by
  have hU : (∑ x ∈ Finset.range (high + 1), x) = triangle high := by
    rw [Finset.sum_range_id]
    simp only [triangle, Nat.add_sub_cancel, Nat.mul_comm]
  have hL : (∑ x ∈ Finset.range low, x) = triangle (low - 1) := by
    rw [Finset.sum_range_id]
    have h : low - 1 + 1 = low := by omega
    simp only [triangle, h, Nat.mul_comm]
  have hI : Finset.Ico low (high + 1) = Finset.Icc low high := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h := Finset.sum_range_add_sum_Ico (fun x : ℕ => x) (show low ≤ high + 1 by omega)
  rw [hI, hU, hL] at h
  omega

def forceNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceNat_eq (n : ℕ) (f : ℕ → Bool) : forceNat n f = f n := by cases n <;> rfl


end HonakerFinite


namespace HonakerHint

inductive CodeTree where
  | leaf (delta extra : ℕ)
  | fork (left right : CodeTree)

noncomputable def readHint (tree : CodeTree) (code : ℕ) : ℕ × ℕ × ℕ :=
  CodeTree.rec (motive := fun _ => ℕ → ℕ × ℕ × ℕ)
    (fun delta extra code => (delta, extra, code))
    (fun _ _ left right code => if code % 2 = 0 then left (code / 2) else right (code / 2)) tree code

def hintTree : CodeTree := (.fork (.fork (.leaf 0 1) (.fork (.leaf 2 2) (.fork (.fork (.fork (.leaf 0 4) (.fork (.leaf 1 4) (.leaf 6 4))) (.leaf 4 3)) (.fork (.leaf 0 3) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0 10) (.fork (.leaf 0 11) (.leaf 5 8))) (.leaf 0 9)) (.fork (.leaf 10 5) (.fork (.fork (.leaf 6 11) (.fork (.leaf 14 10) (.fork (.leaf 14 8) (.leaf 1 11)))) (.fork (.fork (.fork (.leaf 9 7) (.leaf 6 13)) (.fork (.leaf 14 7) (.fork (.leaf 16 10) (.leaf 8 13)))) (.fork (.fork (.fork (.leaf 4 13) (.leaf 14 9)) (.fork (.leaf 13 2) (.leaf 11 8))) (.fork (.fork (.leaf 0 12) (.leaf 12 14)) (.fork (.leaf 12 13) (.fork (.leaf 6 2) (.leaf 9 9))))))))) (.fork (.fork (.leaf 4 10) (.fork (.leaf 8 11) (.fork (.fork (.fork (.fork (.fork (.leaf 18 13) (.leaf 16 8)) (.fork (.leaf 4 14) (.leaf 11 1))) (.fork (.fork (.leaf 18 11) (.leaf 15 4)) (.fork (.leaf 7 10) (.leaf 5 11)))) (.fork (.fork (.fork (.leaf 2 12) (.leaf 12 15)) (.fork (.leaf 0 13) (.leaf 8 15))) (.fork (.fork (.leaf 11 4) (.leaf 5 12)) (.fork (.leaf 16 13) (.leaf 15 9))))) (.leaf 9 4)))) (.fork (.leaf 5 6) (.leaf 10 8)))) (.fork (.fork (.leaf 10 6) (.leaf 6 9)) (.leaf 5 1))) (.leaf 3 3)) (.fork (.fork (.leaf 6 7) (.fork (.fork (.fork (.leaf 7 4) (.fork (.leaf 12 8) (.leaf 8 10))) (.leaf 5 5)) (.leaf 6 8))) (.fork (.fork (.leaf 5 3) (.leaf 4 8)) (.fork (.leaf 8 7) (.fork (.fork (.fork (.fork (.leaf 7 6) (.fork (.leaf 12 11) (.fork (.leaf 10 12) (.leaf 12 12)))) (.leaf 10 10)) (.fork (.leaf 3 8) (.leaf 1 9))) (.fork (.fork (.leaf 7 5) (.fork (.leaf 12 10) (.leaf 12 7))) (.fork (.leaf 2 10) (.fork (.leaf 10 11) (.fork (.fork (.leaf 10 13) (.fork (.fork (.leaf 16 9) (.leaf 11 6)) (.leaf 14 11))) (.leaf 6 12)))))))))) (.leaf 4 4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2 6) (.fork (.leaf 2 7) (.leaf 4 1))) (.leaf 4 5)) (.fork (.fork (.fork (.fork (.leaf 0 0) (.leaf 8 4)) (.leaf 4 7)) (.leaf 4 6)) (.leaf 2 5))) (.leaf 4 2)) (.leaf 0 2)) (.fork (.fork (.fork (.leaf 2 4) (.fork (.fork (.fork (.fork (.fork (.leaf 0 8) (.fork (.fork (.fork (.leaf 4 11) (.fork (.leaf 5 9) (.leaf 3 9))) (.leaf 7 1)) (.leaf 7 3))) (.fork (.fork (.leaf 3 7) (.fork (.fork (.leaf 9 2) (.fork (.leaf 12 6) (.fork (.leaf 9 1) (.leaf 9 6)))) (.leaf 6 10))) (.leaf 3 6))) (.leaf 3 4)) (.leaf 6 5)) (.fork (.leaf 3 1) (.fork (.fork (.fork (.leaf 8 8) (.fork (.leaf 7 2) (.fork (.fork (.fork (.fork (.fork (.leaf 14 12) (.leaf 11 3)) (.fork (.leaf 7 8) (.leaf 16 11))) (.fork (.fork (.leaf 11 2) (.leaf 8 14)) (.fork (.leaf 5 10) (.fork (.leaf 18 10) (.leaf 7 9))))) (.leaf 12 9)) (.leaf 10 9)))) (.leaf 0 7)) (.fork (.leaf 5 2) (.fork (.fork (.leaf 1 8) (.fork (.fork (.leaf 5 7) (.fork (.leaf 7 7) (.leaf 9 3))) (.fork (.fork (.leaf 1 10) (.leaf 2 11)) (.fork (.fork (.leaf 9 5) (.leaf 4 12)) (.fork (.leaf 8 12) (.leaf 3 10)))))) (.leaf 1 7))))))) (.leaf 2 3)) (.fork (.fork (.leaf 1 2) (.fork (.fork (.leaf 3 2) (.fork (.leaf 0 6) (.fork (.leaf 3 5) (.leaf 8 6)))) (.leaf 1 3))) (.fork (.fork (.fork (.fork (.leaf 6 6) (.fork (.fork (.fork (.leaf 8 9) (.leaf 2 9)) (.leaf 5 4)) (.leaf 8 5))) (.leaf 0 5)) (.fork (.fork (.leaf 1 5) (.fork (.fork (.fork (.leaf 4 9) (.leaf 10 7)) (.leaf 2 8)) (.leaf 1 6))) (.leaf 6 3))) (.leaf 1 1))))) (.leaf 2 1)))

noncomputable def decode (previous code : ℕ) : ℕ × ℕ × ℕ :=
  let hint := readHint hintTree code
  let jump := if hint.1 % 2 = 0 then previous + hint.1 / 2 else previous - (hint.1 + 1) / 2
  (jump, hint.2.1, hint.2.2)


end HonakerHint


namespace HonakerBitsFast

open HonakerDense

structure Raw where
  low : ℕ
  high : ℕ
  mask : ℕ
  holes : ℕ
  holeSum : ℕ

def Raw.count (s : Raw) := s.high + 1 - s.low - s.holes

def Raw.total (s : Raw) := triangle s.high - triangle (s.low - 1) - s.holeSum

def seek (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun _ lo _ => lo)
    (fun _ loop mask lo hi =>
      let mid := (lo + hi) / 2
      if Nat.blt 0 (Nat.shiftRight mask mid) then loop mask mid hi else loop mask lo mid) fuel

def stats (fuel : ℕ) : ℕ → ℕ → Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Option (ℕ × ℕ))
    (fun mask _ => if mask = 0 then some (0, 0) else none)
    (fun _ loop mask cap =>
      if mask = 0 then some (0, 0) else
        let p := seek 20 mask 0 cap
        if Nat.testBit mask p then
          match loop (Nat.xor mask (Nat.shiftLeft 1 p)) cap with
          | none => none
          | some t => some (t.1 + 1, t.2 + p)
        else none) fuel

def firstPair (fuel : ℕ) : Raw → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => Raw → ℕ → ℕ → ℕ × ℕ)
    (fun _ wanted _ => (0, wanted))
    (fun _ loop s wanted a =>
      let b := wanted - a
      if Nat.ble s.low a && Nat.blt a b && Nat.ble b s.high &&
        !(Nat.testBit s.mask a) && !(Nat.testBit s.mask b) then (a, b)
      else loop s wanted (a + 1)) fuel

def forceRaw (s : Raw) (f : Raw → Bool) : Bool :=
  HonakerFinite.forceNat s.low fun low => HonakerFinite.forceNat s.high fun high =>
  HonakerFinite.forceNat s.mask fun mask => HonakerFinite.forceNat s.holes fun holes =>
  HonakerFinite.forceNat s.holeSum fun holeSum => f ⟨low, high, mask, holes, holeSum⟩


end HonakerBitsFast


namespace HonakerBitsFast

open scoped BigOperators

def bits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

@[simp] theorem mem_bits (n i : ℕ) : i ∈ bits n ↔ n.testBit i = true := by
  simp only [bits, List.mem_toFinset, Nat.mem_bitIndices]

@[simp] theorem bits_zero : bits 0 = ∅ := rfl

@[simp] theorem bits_pow (p : ℕ) : bits (Nat.shiftLeft 1 p) = {p} := by
  ext i
  simp only [mem_bits, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
    decide_eq_true_eq, Finset.mem_singleton]
  exact eq_comm

theorem bits_or (a b : ℕ) : bits (Nat.lor a b) = bits a ∪ bits b := by
  ext i
  simp only [mem_bits, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, Finset.mem_union]

theorem bits_xor (a b : ℕ) : bits (Nat.xor a b) = (bits a \ bits b) ∪ (bits b \ bits a) := by
  ext i
  simp only [mem_bits, Nat.xor_eq, Nat.testBit_xor, Finset.mem_union, Finset.mem_sdiff]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem bits_toggle (a p : ℕ) (hp : p ∈ bits a) :
    bits (Nat.xor a (Nat.shiftLeft 1 p)) = (bits a).erase p := by
  rw [bits_xor, bits_pow]
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨hi, hne⟩ | ⟨heq, hnot⟩)
    · exact ⟨hne, hi⟩
    · subst i
      exact False.elim (hnot hp)
  · intro h
    exact Or.inl ⟨h.2, h.1⟩

def retained (mask lo hi : ℕ) : ℕ :=
  Nat.xor (mask % Nat.shiftLeft 1 (hi + 1)) (mask % Nat.shiftLeft 1 lo)

theorem bits_retained (mask lo hi : ℕ) (hlo : lo ≤ hi) :
    bits (retained mask lo hi) = (bits mask).filter (fun i => lo ≤ i ∧ i ≤ hi) := by
  ext i
  simp only [retained, mem_bits, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul,
    Nat.xor_eq, Nat.testBit_xor, Nat.testBit_mod_two_pow, Finset.mem_filter]
  by_cases hlow : lo ≤ i
  · have hnot : ¬i < lo := by omega
    by_cases hhi : i ≤ hi
    · have hlt : i < hi + 1 := by omega
      simp [hnot, hlt, hlow, hhi]
    · have hnlt : ¬i < hi + 1 := by omega
      simp [hnot, hnlt, hlow, hhi]
  · have hsmall : i < lo := by omega
    have hhi : i < hi + 1 := by omega
    simp [hsmall, hhi, hlow]

theorem bits_removed (mask lo hi : ℕ) (hlo : lo ≤ hi) :
    bits (Nat.xor mask (retained mask lo hi)) = bits mask \ bits (retained mask lo hi) := by
  have hsub : bits (retained mask lo hi) ⊆ bits mask := by
    rw [bits_retained mask lo hi hlo]
    exact Finset.filter_subset _ _
  rw [bits_xor]
  have he : bits (retained mask lo hi) \ bits mask = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
  rw [he, Finset.union_empty]

theorem stats_zero (mask cap : ℕ) :
    stats 0 mask cap = (if mask = 0 then some (0, 0) else none) := rfl

theorem stats_succ (fuel mask cap : ℕ) :
    stats (fuel + 1) mask cap =
      (if mask = 0 then some (0, 0) else
        let p := seek 20 mask 0 cap
        if Nat.testBit mask p then
          match stats fuel (Nat.xor mask (Nat.shiftLeft 1 p)) cap with
          | none => none
          | some t => some (t.1 + 1, t.2 + p)
        else none) := rfl

theorem stats_sound (fuel mask cap count total : ℕ) (hc : stats fuel mask cap = some (count, total)) :
    (bits mask).card = count ∧ (∑ x ∈ bits mask, x) = total := by
  induction fuel generalizing mask count total with
  | zero =>
    rw [stats_zero] at hc
    by_cases hz : mask = 0
    · rw [if_pos hz] at hc
      subst mask
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      simp [← hc.1, ← hc.2]
    · rw [if_neg hz] at hc
      contradiction
  | succ fuel ih =>
    rw [stats_succ] at hc
    by_cases hz : mask = 0
    · rw [if_pos hz] at hc
      subst mask
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      simp [← hc.1, ← hc.2]
    · rw [if_neg hz] at hc
      dsimp only at hc
      by_cases hp : Nat.testBit mask (seek 20 mask 0 cap) = true
      · rw [if_pos hp] at hc
        cases hs : stats fuel (Nat.xor mask (Nat.shiftLeft 1 (seek 20 mask 0 cap))) cap with
        | none => simp only [hs, reduceCtorEq] at hc
        | some data =>
          rw [hs] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          have ht := ih _ _ _ hs
          have hmem : seek 20 mask 0 cap ∈ bits mask := (mem_bits _ _).mpr hp
          rw [bits_toggle _ _ hmem] at ht
          have hcard := Finset.card_erase_add_one hmem
          have hsum := Finset.sum_erase_add (s := bits mask) (f := fun x : ℕ => x) hmem
          constructor <;> omega
      · rw [if_neg hp] at hc
        contradiction

end HonakerBitsFast


namespace HonakerBitsFast

open scoped BigOperators
open HonakerDense

def Raw.available (s : Raw) : Finset ℕ := Finset.Icc s.low s.high \ bits s.mask

def Raw.WellFormed (s : Raw) : Prop :=
  1 ≤ s.low ∧ s.low ≤ s.high ∧ bits s.mask ⊆ Finset.Icc s.low s.high ∧
    s.holes = (bits s.mask).card ∧ s.holeSum = ∑ x ∈ bits s.mask, x

theorem interpretation (s : Raw) (hw : s.WellFormed) :
    s.available.card = s.count ∧ (∑ x ∈ s.available, x) = s.total := by
  have hc := Finset.card_sdiff_of_subset hw.2.2.1
  rw [Nat.card_Icc] at hc
  have hs := Finset.sum_sdiff (f := fun x : ℕ => x) hw.2.2.1
  rw [HonakerFinite.interval_total s.low s.high hw.1 hw.2.1] at hs
  change s.available.card = s.high + 1 - s.low - (bits s.mask).card at hc
  change (∑ x ∈ s.available, x) + (∑ x ∈ bits s.mask, x) =
    triangle s.high - triangle (s.low - 1) at hs
  simp only [Raw.count, Raw.total]
  rw [hw.2.2.2.1, hw.2.2.2.2]
  exact ⟨hc, by omega⟩

def put (s : Raw) (v : ℕ) : Raw :=
  if s.low ≤ v ∧ v ≤ s.high ∧ s.mask.testBit v = false then
    ⟨s.low, s.high, Nat.lor s.mask (Nat.shiftLeft 1 v), s.holes + 1, s.holeSum + v⟩
  else s

theorem put_properties (s : Raw) (v : ℕ) (hw : s.WellFormed) :
    (put s v).WellFormed ∧ (put s v).available ⊆ s.available := by
  unfold put
  split_ifs with hv
  · have hb : bits (Nat.lor s.mask (Nat.shiftLeft 1 v)) = insert v (bits s.mask) := by
      rw [bits_or, bits_pow, Finset.union_singleton]
    have hnot : v ∉ bits s.mask := by
      intro h
      have ht := (mem_bits _ _).mp h
      rw [hv.2.2] at ht
      contradiction
    constructor
    · refine ⟨hw.1, hw.2.1, ?_, ?_, ?_⟩
      · change bits (Nat.lor s.mask (Nat.shiftLeft 1 v)) ⊆ Finset.Icc s.low s.high
        rw [hb]
        exact Finset.insert_subset (Finset.mem_Icc.mpr ⟨hv.1, hv.2.1⟩) hw.2.2.1
      · change s.holes + 1 = (bits (Nat.lor s.mask (Nat.shiftLeft 1 v))).card
        rw [hb, Finset.card_insert_of_notMem hnot, hw.2.2.2.1]
      · change s.holeSum + v = ∑ x ∈ bits (Nat.lor s.mask (Nat.shiftLeft 1 v)), x
        rw [hb, Finset.sum_insert hnot, hw.2.2.2.2]
        omega
    · intro x hx
      obtain ⟨hxi, hxm⟩ := Finset.mem_sdiff.mp hx
      apply Finset.mem_sdiff.mpr
      refine ⟨hxi, ?_⟩
      intro hOld
      apply hxm
      rw [hb]
      exact Finset.mem_insert_of_mem hOld
  · exact ⟨hw, Finset.Subset.refl _⟩

def clipped (s : Raw) (lo hi : ℕ) (data : ℕ × ℕ) : Raw :=
  ⟨lo, hi, retained s.mask lo hi, s.holes - data.1, s.holeSum - data.2⟩

theorem clipped_properties (s : Raw) (lo hi fuel : ℕ) (data : ℕ × ℕ) (hw : s.WellFormed)
    (hcuts : s.low ≤ lo ∧ lo ≤ hi ∧ hi ≤ s.high)
    (hst : stats fuel (Nat.xor s.mask (retained s.mask lo hi)) (s.high + 1) = some data) :
    (clipped s lo hi data).WellFormed ∧ (clipped s lo hi data).available ⊆ s.available := by
  have hf := bits_retained s.mask lo hi hcuts.2.1
  have hsub : bits (retained s.mask lo hi) ⊆ bits s.mask := by
    rw [hf]
    exact Finset.filter_subset _ _
  have ht := stats_sound fuel (Nat.xor s.mask (retained s.mask lo hi)) (s.high + 1) data.1 data.2 hst
  rw [bits_removed s.mask lo hi hcuts.2.1] at ht
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hs := Finset.sum_sdiff (f := fun x : ℕ => x) hsub
  have hp : 1 ≤ s.low := hw.1
  constructor
  · refine ⟨by change 1 ≤ lo; omega, hcuts.2.1, ?_, ?_, ?_⟩
    · change bits (retained s.mask lo hi) ⊆ Finset.Icc lo hi
      rw [hf]
      intro x hx
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hx).2
    · change s.holes - data.1 = (bits (retained s.mask lo hi)).card
      have h := hw.2.2.2.1
      omega
    · change s.holeSum - data.2 = ∑ x ∈ bits (retained s.mask lo hi), x
      have h := hw.2.2.2.2
      omega
  · intro x hx
    obtain ⟨hxi, hxm⟩ := Finset.mem_sdiff.mp hx
    have hxb := Finset.mem_Icc.mp hxi
    change lo ≤ x ∧ x ≤ hi at hxb
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro hOld
    apply hxm
    change x ∈ bits (retained s.mask lo hi)
    rw [hf]
    exact Finset.mem_filter.mpr ⟨hOld, hxb⟩

def trim (s : Raw) (r lo hi : ℕ) : Raw :=
  if s.low ≤ lo ∧ lo ≤ hi ∧ hi ≤ s.high then
    match stats (2 * r + 2) (Nat.xor s.mask (retained s.mask lo hi)) (s.high + 1) with
    | none => s
    | some data => clipped s lo hi data
  else s

theorem trim_properties (s : Raw) (r lo hi : ℕ) (hw : s.WellFormed) :
    (trim s r lo hi).WellFormed ∧ (trim s r lo hi).available ⊆ s.available := by
  unfold trim
  split_ifs with hcuts
  · cases hst : stats (2 * r + 2) (Nat.xor s.mask (retained s.mask lo hi)) (s.high + 1) with
    | none => exact ⟨hw, Finset.Subset.refl _⟩
    | some data => exact clipped_properties s lo hi (2 * r + 2) data hw hcuts hst
  · exact ⟨hw, Finset.Subset.refl _⟩

def safeAdvance (s : Raw) (r target lo hi : ℕ) : Raw :=
  if r = 1 then put s target else
    let middle := trim s r lo hi
    let wanted := target - (s.total - middle.total)
    let pair := firstPair (2 * r + 2) middle wanted (max lo (wanted - hi))
    put (put middle pair.1) pair.2

theorem safeAdvance_properties (s : Raw) (r target lo hi : ℕ) (hw : s.WellFormed) :
    (safeAdvance s r target lo hi).WellFormed ∧ (safeAdvance s r target lo hi).available ⊆ s.available := by
  unfold safeAdvance
  split_ifs
  · exact put_properties s target hw
  · have hm := trim_properties s r lo hi hw
    let middle := trim s r lo hi
    let wanted := target - (s.total - middle.total)
    let pair := firstPair (2 * r + 2) middle wanted (max lo (wanted - hi))
    have ha := put_properties middle pair.1 hm.1
    have hb := put_properties (put middle pair.1) pair.2 ha.1
    exact ⟨hb.1, Finset.Subset.trans hb.2 (Finset.Subset.trans ha.2 hm.2)⟩

theorem forceRaw_eq (s : Raw) (f : Raw → Bool) : forceRaw s f = f s := by
  cases s
  simp only [forceRaw, HonakerFinite.forceNat_eq]

noncomputable def safeRun (fuel : ℕ) : ℕ → ℕ → ℕ → Raw → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Raw → ℕ → ℕ → Bool)
    (fun r n target s _ _ => Nat.beq r n && Nat.beq s.count n && Nat.beq s.total target)
    (fun _ loop r n target s previous code =>
      let decoded := HonakerHint.decode previous code
      HonakerFinite.forceNat decoded.1 fun jump => HonakerFinite.forceNat decoded.2.2 fun rest =>
      forceRaw (safeAdvance s r target (s.low + jump) (s.high - (r - 2 + decoded.2.1 - jump))) fun next =>
      (Nat.blt r n && Nat.beq (next.count + r) s.count && Nat.beq (next.total + target) s.total) &&
        loop (r + 1) n target next jump rest) fuel

theorem safeRun_zero (r n target : ℕ) (s : Raw) (previous code : ℕ) :
    safeRun 0 r n target s previous code =
      (Nat.beq r n && Nat.beq s.count n && Nat.beq s.total target) := rfl

theorem safeRun_succ_forced (fuel r n target : ℕ) (s : Raw) (previous code : ℕ) :
    safeRun (fuel + 1) r n target s previous code =
      (let decoded := HonakerHint.decode previous code
       HonakerFinite.forceNat decoded.1 fun jump => HonakerFinite.forceNat decoded.2.2 fun rest =>
       forceRaw (safeAdvance s r target (s.low + jump) (s.high - (r - 2 + decoded.2.1 - jump))) fun next =>
       (Nat.blt r n && Nat.beq (next.count + r) s.count && Nat.beq (next.total + target) s.total) &&
         safeRun fuel (r + 1) n target next jump rest) := rfl

theorem safeRun_succ (fuel r n target : ℕ) (s : Raw) (previous code : ℕ) :
    safeRun (fuel + 1) r n target s previous code =
      (let decoded := HonakerHint.decode previous code
       let next := safeAdvance s r target (s.low + decoded.1) (s.high - (r - 2 + decoded.2.1 - decoded.1))
       (Nat.blt r n && Nat.beq (next.count + r) s.count && Nat.beq (next.total + target) s.total) &&
         safeRun fuel (r + 1) n target next decoded.1 decoded.2.2) := by
  rw [safeRun_succ_forced]
  simp only [HonakerFinite.forceNat_eq, forceRaw_eq]

noncomputable def safeCheck (n code : ℕ) : Bool :=
  let k := n / 3
  let h := n - k
  let M := triangle n - triangle k
  let S := (triangle M + (h - 1)) / h
  let d := M + 1 - (h * S - triangle M)
  let s : Raw := ⟨1, M + 1, Nat.shiftLeft 1 d, 1, d⟩
  decide (1 ≤ d ∧ d ≤ M + 1) && safeRun (n - (k + 1)) (k + 1) n S s 0 code

theorem safeRun_sound (fuel r n target : ℕ) (s : Raw) (previous code : ℕ)
    (hw : s.WellFormed) (hcheck : safeRun fuel r n target s previous code = true) :
    ∃ rows : ℕ → Finset ℕ,
      (∀ j, r ≤ j → j ≤ n → rows j ⊆ s.available ∧ (rows j).card = j ∧
        (∑ x ∈ rows j, x) = target) ∧
      ∀ i j, r ≤ i → i ≤ n → r ≤ j → j ≤ n → i ≠ j → Disjoint (rows i) (rows j) := by
  cases fuel with
  | zero =>
    rw [safeRun_zero] at hcheck
    simp only [Bool.and_eq_true_eq_eq_true_and_eq_true, Nat.beq_eq, and_assoc] at hcheck
    obtain ⟨hr, hc, hs⟩ := hcheck
    subst r
    have hi := interpretation s hw
    refine ⟨fun _ => s.available, ?_, ?_⟩
    · intro j hj hjn
      have heq : j = n := by omega
      subst j
      exact ⟨Finset.Subset.refl _, hi.1.trans hc, hi.2.trans hs⟩
    · intro i j hi hin hj hjn hij
      omega
  | succ fuel =>
    let decoded := HonakerHint.decode previous code
    let next := safeAdvance s r target (s.low + decoded.1) (s.high - (r - 2 + decoded.2.1 - decoded.1))
    rw [safeRun_succ] at hcheck
    change ((Nat.blt r n && Nat.beq (next.count + r) s.count &&
      Nat.beq (next.total + target) s.total) &&
      safeRun fuel (r + 1) n target next decoded.1 decoded.2.2) = true at hcheck
    simp only [Bool.and_eq_true_eq_eq_true_and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcheck
    obtain ⟨⟨⟨hrn, hc⟩, hs⟩, hrest⟩ := hcheck
    have hprop := safeAdvance_properties s r target (s.low + decoded.1) (s.high - (r - 2 + decoded.2.1 - decoded.1)) hw
    have hw' := hprop.1
    have hsub := hprop.2
    have ho := interpretation s hw
    have hn := interpretation next hw'
    change next.available ⊆ s.available at hsub
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hsum := Finset.sum_sdiff (f := fun x : ℕ => x) hsub
    have hrow : (s.available \ next.available).card = r ∧
        (∑ x ∈ s.available \ next.available, x) = target := by
      constructor <;> omega
    obtain ⟨tail, htail, hdisj⟩ := safeRun_sound fuel (r + 1) n target next decoded.1 decoded.2.2 hw' hrest
    let row := s.available \ next.available
    have hrowDisj : ∀ j, r + 1 ≤ j → j ≤ n → Disjoint row (tail j) := by
      intro j hj hjn
      apply Finset.disjoint_left.mpr
      intro x hxrow hxtail
      exact (Finset.mem_sdiff.mp hxrow).2 ((htail j hj hjn).1 hxtail)
    let rows := fun j => if j = r then row else tail j
    refine ⟨rows, ?_, ?_⟩
    · intro j hj hjn
      dsimp only [rows]
      by_cases heq : j = r
      · subst j
        rw [if_pos rfl]
        exact ⟨Finset.sdiff_subset, hrow⟩
      · rw [if_neg heq]
        have ht := htail j (by omega) hjn
        exact ⟨Finset.Subset.trans ht.1 hsub, ht.2⟩
    · intro i j hi hin hj hjn hij
      dsimp only [rows]
      by_cases hieq : i = r
      · subst i
        rw [if_pos rfl, if_neg (Ne.symm hij)]
        exact hrowDisj j (by omega) hjn
      · rw [if_neg hieq]
        by_cases hjeq : j = r
        · subst j
          rw [if_pos rfl]
          exact (hrowDisj i (by omega) hin).symm
        · rw [if_neg hjeq]
          exact hdisj i j (by omega) hin (by omega) hjn hij
termination_by fuel
decreasing_by omega



theorem safeCheck_sound (n code : ℕ) (hcheck : safeCheck n code = true) : Dense n := by
  let k := n / 3
  let h := n - k
  let M := triangle n - triangle k
  let S := (triangle M + (h - 1)) / h
  let d := M + 1 - (h * S - triangle M)
  let s : Raw := ⟨1, M + 1, Nat.shiftLeft 1 d, 1, d⟩
  change (decide (1 ≤ d ∧ d ≤ M + 1) &&
    safeRun (n - (k + 1)) (k + 1) n S s 0 code) = true at hcheck
  have hsplit : decide (1 ≤ d ∧ d ≤ M + 1) = true ∧
      safeRun (n - (k + 1)) (k + 1) n S s 0 code = true := by simpa using hcheck
  obtain ⟨hguard, hrun⟩ := hsplit
  have hd := of_decide_eq_true hguard
  have hw : s.WellFormed := by
    refine ⟨by change 1 ≤ 1; omega, by change 1 ≤ M + 1; omega, ?_, ?_, ?_⟩
    · change bits (Nat.shiftLeft 1 d) ⊆ Finset.Icc 1 (M + 1)
      rw [bits_pow]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr hd)
    · change 1 = (bits (Nat.shiftLeft 1 d)).card
      rw [bits_pow, Finset.card_singleton]
    · change d = ∑ x ∈ bits (Nat.shiftLeft 1 d), x
      rw [bits_pow, Finset.sum_singleton]
  obtain ⟨rows, hrows, hdisj⟩ := safeRun_sound (n - (k + 1)) (k + 1) n S s 0 code hw hrun
  refine ⟨fun i => rows (i + 1), ?_, ?_⟩
  · intro i hi hin
    have hrow := hrows (i + 1) (by omega) (by omega)
    refine ⟨hrow.2.1, ?_, hrow.2.2⟩
    intro v hv
    have hb := (Finset.mem_sdiff.mp (hrow.1 hv)).1
    have hB := Finset.mem_Icc.mp hb
    change 1 ≤ v ∧ v ≤ M + 1 at hB
    exact ⟨by omega, hB.2⟩
  · intro i j hi hin hj hjn hij
    exact hdisj (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega)

end HonakerBitsFast


namespace HonakerBatch

noncomputable def checks (start : ℕ) (codes : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun code _ loop n => (Nat.blt n 2 || HonakerBitsFast.safeCheck n code) && loop (n + 1)) codes start

theorem checks_nil (start : ℕ) : checks start [] = true := rfl

theorem checks_cons (start code : ℕ) (codes : List ℕ) :
    checks start (code :: codes) =
      ((Nat.blt start 2 || HonakerBitsFast.safeCheck start code) && checks (start + 1) codes) := rfl

theorem checks_append (start : ℕ) (left right : List ℕ) :
    checks start (left ++ right) = (checks start left && checks (start + left.length) right) := by
  induction left generalizing start with
  | nil => simp only [List.nil_append, checks_nil, List.length_nil, Nat.add_zero, Bool.true_and]
  | cons code codes ih =>
    rw [List.cons_append, checks_cons, checks_cons, ih]
    rw [List.length_cons]
    have h : start + 1 + codes.length = start + (codes.length + 1) := by omega
    rw [h, Bool.and_assoc]

theorem checks_sound (start : ℕ) (codes : List ℕ) (hc : checks start codes = true) :
    ∀ n, start ≤ n → n < start + codes.length → 2 ≤ n →
      ∃ code, HonakerBitsFast.safeCheck n code = true := by
  induction codes generalizing start with
  | nil => intro n hlo hhi; simp only [List.length_nil, Nat.add_zero] at hhi; omega
  | cons code codes ih =>
    rw [checks_cons] at hc
    have hs : (start < 2 ∨ HonakerBitsFast.safeCheck start code = true) ∧ checks (start + 1) codes = true := by
      simpa using hc
    intro n hlo hhi hn₂
    rw [List.length_cons] at hhi
    by_cases heq : n = start
    · subst n
      rcases hs.1 with hsmall | hcode
      · omega
      · exact ⟨code, hcode⟩
    · exact ih (start + 1) hs.2 n (by omega) (by omega) hn₂

theorem block_dense (start count : ℕ) (codes : List ℕ) (hlen : codes.length = count)
    (hc : checks start codes = true) (n : ℕ) (hlo : start ≤ n) (hhi : n < start + count) (hn : 2 ≤ n) :
    HonakerDense.Dense n := by
  obtain ⟨code, hcode⟩ := checks_sound start codes hc n hlo (by omega) hn
  exact HonakerBitsFast.safeCheck_sound n code hcode

end HonakerBatch

namespace HonakerCertificates

def codes0 : List ℕ := [
0,
0,
0,
33,
0,
79905,
6160,
2848,
927452521505,
342032
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked0 : HonakerBatch.checks 0 codes0 = true := by
  decide +kernel

def codes1 : List ℕ := [
224672,
45187472,
61687751713,
45184688,
1180526281104,
1612707816481,
4141172400,
696192448144417,
2033755043856,
789093638896
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked1 : HonakerBatch.checks 10 codes1 = true := by
  decide +kernel

def codes2 : List ℕ := [
39837373188471333921,
646081034393616,
48299557118704,
32428396542484544,
7041172658706211873,
778679176390640,
3074387000936456256,
802905353979578103653409,
1761653828502153200,
26062060457708505605940257
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked2 : HonakerBatch.checks 20 codes2 = true := by
  decide +kernel

def codes3 : List ℕ := [
5883923834683627536,
1989215457311564784,
415078662603179408696091681,
1365760960663288163964944,
2171927250216388240368,
186020294397139223520600128,
553296849931765421889840161,
743844260321065422922736,
190532448399843328921296960,
3513139434386667124796473590440993
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked3 : HonakerBatch.checks 30 codes3 = true := by
  decide +kernel

def codes4 : List ℕ := [
43792209205127104214447088,
7093702124328830409209982144816161,
28693360108437512663540930576,
8693242991534697100552197837808,
239356431477341827607053080773862433,
398244281217607364386223664109584,
453170135309606566220899524592,
283252679910261125097228600394506304,
155797556533859365218347909579802698785,
2452300426018963705047363529233637360
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked4 : HonakerBatch.checks 40 codes4 = true := by
  decide +kernel

def codes5 : List ℕ := [
19619650526069838506818627190933545024,
3511344548621168766042775025107309978657,
2467773884534346224781197466696392688,
76466673423663020448022974484799889340441633,
542529875050208710295021623297356268541968,
15108268942082723341113776576058527728,
906476606148437215863008219387641564244288545,
17832221620588781298208093597241619553687568,
14076431504098594343495344272516544106480,
241880435508062625805418035629564172808347712
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked5 : HonakerBatch.checks 50 codes5 = true := by
  decide +kernel

def codes6 : List ℕ := [
10176378849056809294066142033029352143217697,
2400506046827887855047363652050041081840,
805858766536606723850514238477055653152677952,
4226650969351998475084760817662815307600782369,
10138166451572054079111075988906447791640560,
31872521582590383321707609188403921070961994048545,
68017899101304662494234700571624472695787441592336,
84812653581900823286581483042532033933221220336,
144862078719278617955912208572740709461574575684920353,
37595065869610563593114198657815765000558974992
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked6 : HonakerBatch.checks 60 codes6 = true := by
  decide +kernel

def codes7 : List ℕ := [
3359768240364765406120410909037239371520190959600,
584500400409473723444197114487645877098371622461104192,
19674265835958847530694244847030505389403451157311939617,
2526875086794992169954287316366415213729306231951344,
254085249474217921733958098578600000647274469908544,
2356589718150966695261499201438494112436985587560870970418209,
3705543342548431087950103168962530464256115807600758768,
326881336788701113064697161849244226001363269006412512044065,
21049828840782081182320260614067127040250274524267297609744,
66793391647607336717504666029519621803392799599327694832
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked7 : HonakerBatch.checks 70 codes7 = true := by
  decide +kernel

def codes8 : List ℕ := [
15129913234303714793624228971048511398583576090830914528289,
249163700374418791563513811826655088327032380318806837477480464,
99734262967677012141252770235567768328993000825783832560,
133941932597176405142560767012028201873451754709946551885888,
16447403138172094368300585923136830508513714621104859000541628359713,
76827407131529131864007395334571800618377573430606976765936,
1088020207563870856375553166214941962044939933866016433060103970880,
279764239877253096294217685801642717319289695107255868817802290209,
18833570009151161467340614374431272819948774645461895223693296,
402103270636431738739032377608513606694960608752027558192042799546836001
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked8 : HonakerBatch.checks 80 codes8 = true := by
  decide +kernel

def codes9 : List ℕ := [
8487281982306265611021757300797159176054589871787493712028588021776,
8619714179710383468657439870841237013054650701965174120600147578864,
93683694886254236138901445662207665466637391744769682234924079847121953,
242852790186130924529374541849319664830677051645303603391159737568597088272,
66350750263162654119593873055980528388698474245068428626163808849904,
224922047626943901568898637197476333274644694588387019615833927783669824,
230449931980755248788202156652876033755760589451213301441841250208216802337,
329057765119765409339245699037590480437239922826944176816081761193968,
389489176463932406513723777112744983988425106534711994659565202370445128097856,
70061033783679770646233948085888603979531954010145584242449247878575443436577
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked9 : HonakerBatch.checks 90 codes9 = true := by
  decide +kernel

def codes10 : List ℕ := [
1594021056517564350583525267815574555887532634432031864935556568043504,
141129140175453151869255964236152103329692141213342099820932631764653166364271649,
556965644835100957856778830361188063537309257541811615679309787664998176784,
570337831288924978141468974532557147552707502371773814459925331069156088598512,
3754290971103792600368897963879902010590410089408114889834479749003801211899578754081,
227224576114646736044268822278553668247334751534654323030407602253061809204910594064,
71231856148434834073586847085341906719929563429230758269805482381734563824,
23650221093121465481797163988245330338680262348952529579374006236123006097195393088,
378337017752590938708564442016960904797555430637803100879339518575265535066399777,
385549770642332704152416982556691718184804464788651795112202855084438571962352
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked10 : HonakerBatch.checks 100 codes10 = true := by
  decide +kernel

def codes11 : List ℕ := [
1745194582299153421108681011762668158264638498356820093047384344015041103398559808,
446489205191409768976023464322713014491632975581752904461861365407058731627718927393,
1514815679235537003324410458459883836636055925547921310588146358647139862274363376,
10297459700717462758544183584963547802130576780845696666256507117763329428163366199167624225,
1290533427018253712447346692065788449298291256925935337061510033902541381040052240,
76562620172882980620035782731401611965437830332256207923976310388542602260762608,
13727930636109076226012869696864205918936477491970172886048865979380955740265277710540022817,
369192376085831479744168709693604184463090020272639777097930362738019545601613469712,
1211313974876642580326559527042713993666236399214900064052276545251074698431454639566344176,
606763387692834584538765407831638832686970269374769921744708062789438264287891138666560
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked11 : HonakerBatch.checks 110 codes11 = true := by
  decide +kernel

def codes12 : List ℕ := [
320638211307625764444097378148758951991486106928154588696395359369992393177443329806197793,
19106945108652019595398413164506639457210264222974768904820224770032330377180841455636464,
1550699327109747241622163803616410949917829077447118544863357313089820588343231875533889600,
362210327273776806960461883502766425482062548095211582979226002637412686491847116711328015737889,
172584484168582868064847479353173176003670754412742020713826271208049643461467658683404272,
84294922785436784228556742594177824441712791480181288750416083903493840811679418320977017427797025,
1282228166773147707504098889910851004742931674066818311540133535219425655162165458477714193225744,
26162328706937943015136455490103942200560102655293540268513019837694156090334849288879495540101104,
13469855240792692767199705925182608099201713716827444182347242753154215715466671741390800626721,
874931471266983150402873266964335411245893332905152745190425639800055149114215792937134954512
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked12 : HonakerBatch.checks 120 codes12 = true := by
  decide +kernel

def codes13 : List ℕ := [
407691035564265240460100206230820838677812284256600195032276161075863419528769061986310655561712,
105048032963692639954752932658942783408156360441083089480698193305791992232448195023323923262070848,
1015970944185637288846135563886613684713609561489546386484398541262091298883001459696679190644373087265,
229922913605953760031506350309489213212247132039143253703347022232781263377418349219271285578911728,
190132882068785496017169741906882062857987344675616871116198379648353030528867874602419923927839662144,
1122031062867895280287072533121972592735534165220497952378833329879564423077213104981271758552249523004449,
8937973327653725052779270778534814037964057921184803621969080776750751370237074508437843634847731696,
27194439756766327955641862280445683746114913948273576314986850339526366920628557817734574993580183636747297,
829564644000431988236691725648482977655651993076505886281859199084431033916429082145832000244652048,
445843237594978481277031272744297142708442186426467079625167528794254090768324720435031174397808624
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked13 : HonakerBatch.checks 130 codes13 = true := by
  decide +kernel

def codes14 : List ℕ := [
403100587703411157441650101701654622115202978114220756115514441295992553341620669752157303226312937798910420001,
2816396638652013507254307035961554002506808031356201245073855896654250114669973954505434307474153021610000,
25598849496770292411394447950561102018442646501235333756076303516719132739652403606227462921764720624,
45313088720686958863763020705527674889274820080342690532516888005105896816511005816182124182807776018948160,
412876978204896343901016469163509492247680046246336239736884512555307652705797142694707835134904375620069322941473,
30008183673701465466149762379881293981930069348476090183758660436520550964119180387568402791044290941604261515248,
168487785195752824423559125672598776584558467571801747972562569643583430012582452115763399693170087380508736,
551135133981975186438664211332657267478942190549511600910915866275077318635364803865362557256347501686761219105,
45203991268584836242059134919647710367101633841848110444147658615113249223819609131615030474781230354416,
1103496593337873512249934795463128161796884954369993582560381956638556676735916588846793905931694784323112765826081
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked14 : HonakerBatch.checks 140 codes14 = true := by
  decide +kernel

def codes15 : List ℕ := [
25643248269448381815268686183675246907729962494950881352242068049588655625411643905887853008880987510800,
73603012868609964861418326015288813579909801132173277532365346440702524113641029902802838971389523095332816761901040,
99181658230918363438965124044880070644849654762016988594117733192857386977857243181733745426185333782176152185545761,
10157814710564373787128047133257421546421060264871402596462476781709045426722169539740112773868205928154853800802475022352,
6858630450027817031398508261678786721527044136075370036556691121198326881768176576088707924397191919580436746224,
898985310405609466749427651976168857902050548117479864003720654663785590304857767457091125739177218948008534204480,
1028053698093002431965142229034662963674809372086059824857387910372189215090318845116831465090189187789823731933581960225,
575022770806016293074721787446976246570751535492517685223472161039341367757524768707094605701722874484756938215408,
3923624171276924525312827758039718821894090780582200988901607658420212580697337958430746240725168671394692020222719805743168,
1790035659181122779751386064634331873057073159268438144974097455169277488523288395285469354068472384756530332078617487500321
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked15 : HonakerBatch.checks 150 codes15 = true := by
  decide +kernel

def codes16 : List ℕ := [
1084294455595455896776658832606748993791543031794969159229589341580642056739249960931968009346306102238396021464571826160,
11685217390064998058780948657947162465656398799092905289539950452064407490736703264828041725761063391789524722908169053217,
99209634413980534126920854976365066666084120341853654822127137077869878053948776466292548904124746757316739892403037509648,
203551068642388018611665632098598725416140984182857236243787415777136796126421635537765489739477085689565350952348930032,
6826524345475042688951235647803008249618610785234726956949839946174205092744741175943020768820698327305245127620505409133339550753,
1220101375897777385753737118303489113528468323017227015518016538110080084239417373882843175726209917629542845617474606438416,
10531078046854515963409631339561229747371697362549701664563041988469855480705012719336611815494040905760266564852839862256,
550490620281378676904395421399812349610548308669366355942124442073330756081745258360028693975009684328397632600529992015936,
6684865135957806825672067441275061492219054850892212930506749156094983737489534699263039595356087529816969297294497288690885665,
7722456061660219681678558048125330245224089537512765314299246143810578791758875403229922816747132038793756415980727779184624
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked16 : HonakerBatch.checks 160 codes16 = true := by
  decide +kernel

def codes17 : List ℕ := [
235294747920724756464484576511450153158757817983189997469605390169469242909909704334399959138736625058595288977571366586860298304,
264307933054767525882226531495661212223860114606972862968417301987263197903139155180739625129289626802455684753301851872828613665,
96863888233479276155576540080431706846199153996697904691977385824832801651264901661906600719652058520497001406765745956704240,
6201975923336984922829310655185345938246361457861933326875379729209297628625782132432124216242712495959770235779918150231991329,
28740853795743221018591771386750307566646109906782821406944668699820806375277652039753551632435625532342840588782691481926483548176,
805846346877166316633543520072942212123344586183280885390494695729049646480553121740359619619099987686038415096456993366331376,
296962225956355432404521276949544179816395710139321873634213309895531650682212500360614434648848224486914514900491678944738747425,
1246116037834718018045409371634920196924321030500382457068194891093423546866089425923668780903122405469210998686315448077350684550207504,
270653050116187460819551332183353470924807579989273660752677944754768679035132642424500420742132115012370933083599455864220902477808,
830369488214764814676247308767026381879670051412407929396593746495469548017691639352357833810841124391617529072738503663298253162964181056
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked17 : HonakerBatch.checks 170 codes17 = true := by
  decide +kernel

def codes18 : List ℕ := [
1385246324320361891663020414424262172693750292621282166270110865983243095432388171685461419232490243765563149043631409568623429539350137824289,
32234490511573755544346078927838202479615415929843674858364860131324328053739060931530652042466620094022073161195707775718167400432,
4216266186476879218424310664769384048640488497578337277184293089475726765980874031709591789631589847166340613454446666709714198592,
11875821863452689064177027118706280960093024462221190973630548141529586054915301720104476918515652853300443257996116335223915532861235617883169,
276696024199383026437583457200776601297745188896819811811082386539352381152650527504535477433916230365327872346975030961925081103585264,
37290090683478641540560450760981572546767615492215229567600469156126559219714226800689118091652770962592100169000328159444629567116918919341089,
4038804963651543959529698218014762907178152015595670145304627760581681987803994138046229837756147640973002496910381021387784973431443789840,
4208763991849843762198965478291636263798353291307269804910055432503836911342647727384467324650896854242759127124798777782962316282679280,
40842579346315465358016869824026074617473729165264864642003443466973306615063970924224132095116103491161041435295145841523981029579489547639133905953,
7149149213287891796905178143132478227494397523851003052679388868744144043909235225789191339515108484859560294170320011014490631870328227596572688
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked18 : HonakerBatch.checks 180 codes18 = true := by
  decide +kernel

def codes19 : List ℕ := [
14663801371038342363448543165692687516039505061399976199594455072168232090161606857216886701794332824609085812665237345675287267044255322096,
10868420198572115894589387310534217773506175621183382679046762643898982184637121604213574318301602582276584907065933777515646084567076830636007488,
151657706635032196666394216956452181259816923426325464493730549823438670807947658949963309768663513067230604415791236691696924841568194628673365025,
5131365314229532667947398841367129157272806979060835919143307694192688593483955067279520222981089706544722016889986157830306324647404769366000,
6119012076951410187306286426783820604737731133072380579873034801223544491449286217753927637470531927285365551658153232538973218699211570167799872,
49079798585712107667277005557147261662103555021716134837326945697277753060963521179564398587124028553144173575849577008768282185978611872329953586471969,
283690893412041229960509414760357394732050454271306076329087855131760874571641745029661102795866192727019256003720059812404590888740069342957552,
46648460598224755507142797207515146739213216383851829495742814275819333617153336587229264394944483792553410639064297094703780669562487516854035489,
4439917015740332239834240666435138215038859861616364041466889509008805311633577568998429559555887401162892235602052860050604994267212658225953558952384528,
8046976230740348765618352519550592794754871493075404462593733099480363658498675873218618481137774175099716525502155374476501400257572936739311308784
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked19 : HonakerBatch.checks 190 codes19 = true := by
  decide +kernel

def codes20 : List ℕ := [
6054019349323756076075663983831696705969953751465907512014295298694633375638980852661648344410097576113688731772383756866152862921945772994641380847461409,
531857181579606308170318422092674021791083798786718977476004962196616495022007641121762704983625108106249439168895375611677750261248453188793988270333597712,
312837029591450508275133981058163201260132353800525146168675771572183744777935629970352961477843039319283681390040111777348933496998629309665264,
16146171231817698173923770390821768925664455704461306262094808399631637426059952107312820136160774397959997204202250393471994677738535266584026758635584,
416860990825501324097125405314228678821383383501328584110357954294119002598041434671440995401393622100824996850850772999060206686056321403755202007208584225,
4136692379096154943065351139310320376026315463816199433615079499924883550372748481402747147248033245446818763097196800662032973724677887170265708744688,
68746715320817620339954572452958153844636355305335360448022154180006581728632829663585005193511083327725218210750099831207743061760899661465728026983714644032,
505145713571861457560074195250963578243302545844093625211921996895859611379044444646934009548292779629003834125510239981536048691011467138110995187749643297,
7921041690526840420064973863453784807609794331448486292532524180959583836780851545571226707668278453950686403566385241980052889886620238487571772985328,
2567738735936579603071519505321469131434248908917867062757612043720168270083964986343678706713074861021093896406954445488224508450667495436730100810742845482017
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked20 : HonakerBatch.checks 200 codes20 = true := by
  decide +kernel

def codes21 : List ℕ := [
1504287785584112696015896218741169474612736015421666061058523031792866516205310561156695665190601566801379793191431017875715390162815541703310935331729133508624,
162314217270071914647106682344473702744319695546130409419691330990215253500347633334556326105248300020668216048051597403226245469581549019755796171963440812016,
20856941984273961844826929806205887253713470186777262074233238947894157420583077100546554551682042667848331363861740535194785787814913340782076391598883182993286177,
1547718457148869966224303728317255045854177377798515812265575991613014643419063382711082036654407010342419291002371548788445916570047851232717470914383573915664,
270337973338371220505574035613492158436550005063463149197951131309605774310255855356289553045335257348169225442072452558835349606905244065043578729605877744,
55371819401621088640921693391337797420399802704934793268458389798770098600064807473731642842236948776246083066348894020710520827503506133198262583122951004224,
304901496902956284329075572369641900615242845156244046731160116247425905889930610172589767580498023193952475715123954409684423728844697537563901651555016550198435406881,
802479456818846205612787401927624303029615703027414394652940224203788032766644413639591363036660308649846713304732141446241002580419438864772091020872745019874725872,
17380504250318731128301650449432316944831016479117635973647179976460491892130571023397819280021966625326830303860100455498238892325322330269156807773143910862938176,
123625398980211661346079847246502272551093233356739800852823755589479742039188728757269833470198826584565853428819451903299810374089559846230178839188394163377231265555489
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked21 : HonakerBatch.checks 210 codes21 = true := by
  decide +kernel

def codes22 : List ℕ := [
6427925277156514259854027056813570097806663769331924471183438339134640469643500941844813081137244239353181396714613957029730167474646812762221601708048685070421196787696,
21871221848151671409095871596734084358298044740901927371077596868936670076459382407846539013974675529435376867674299485066632255250118262312459191842418599894820877050913,
35445485580215135613721314867704973971414769093769711547761345803612379637262046048182014096480813429539591885692608700927982516524900538993794262838227049155368976,
23112439261783479564848879162562905950871916629186916151441858021811965970801026217758747502502340020918692378026377650954804796357099865676048152253101300897470806478832,
52165410022939795456551481805219682185805957457619155160154799489905689899240452495091231871171819009534186734424121348218882456922113355670287218369585438961612174083208848417,
16920179810470863513481198590827437042012949052706132889833251205277402245220841253158282365681509025849635981554378765361363222113819497555905459811675681542398515216,
27747218660076017770722210713345093518581445003736518783181945153714139489021543275457790785366394385017254593397662921640239575106126171438406240914322248483581381824496,
159457453961022773180947859199446412035683881462487900536446265075744887888781986587680831553739559512386134815899607645655198098749239274401804995971963089811030054847274147904,
16508440552888791911450718635652200812813618877797583425590393399240488854013840426982215957042621802028650520833589414557366277585235251477428785206952746079841022366671297340449,
2288531733113504567230114034100107489828385399738737766606606397184017499544424220962368525314397525656429280743052230516693982759828420585769468293062674647838871536
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked22 : HonakerBatch.checks 220 codes22 = true := by
  decide +kernel

def codes23 : List ℕ := [
78083003785898189863614353573367103597775173187768742198621349301088095733769904900991951629183000158091687324842255460315397150006066136328766813082868793734172916776913461312,
37210193603646170214318510447514331150390866286853695932321241660218347360697064463403837099207958471360369163250671037378456772589523098758250236811535164043922138902147887031329,
338187011175672725662674527803216234878814663276459729484371264612521515409722568656564283120776002097800215252553830219543104141072665918177099742648239509314311540720,
3684812038881741853038526165653584508336672389920498114457165274577940326631032762824448421604927946908801884239722379156752269558462002786990614702032646109676842001371678975009,
175776752350529425289095747967857106742246821487062606661442492567873903781071458362333142262962588814496487359363372142481052362611317677718351709682421932991314045412582589700112,
743853556964124446174571012457998636463480000379505989525492193261042340003704524453817993766462231198699352249409498196761738907322903377464903686316969638868086699282386928,
30907886170106474773293363931915078500468236369917022776174428381324334263202553771912775508733402419918531546393854445129713537945631368947084335738542585584872774938506536494113,
114416254699329082125547094087473912589767589282622591296430943299436063464644549099447599663010970078576065816580886682264475894074849357792505730375923934909652614280474194319376,
1849628287134429634040721597364538263548406056607982097315683988971325397169051529362873118227238599348445211184838774218938117907845470132629964251297039744736108046665633776,
5363576767411445572256039302470236989700579895932028074339022950514439426861250013472709957268627176482775992789154743848201362516019783327761241315223633893247251984497625871330959424
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked23 : HonakerBatch.checks 230 codes23 = true := by
  decide +kernel

def codes24 : List ℕ := [
6332903676679428069208049155162620175988907054900207432689152277572669856111497742031242755915840613739260196974988008025176689613328161409617468658537650420431463930009933790077985,
257666574938183796918355191651136856491892682875821548602289385715511633948409881577918805793928829126387110460827720188536136438669024348899909367804018400498236515383429800382448,
140012948238237916915132343411480106988571419445479306293909063183675241331043593716391531088408799959541447587425041963780651082661603420988354768927789373897041431798341696,
3073433228689838443857111970757856337296362718410803754221860068604278249598038701532581683670823453431291809747289480647135874042392281840159010187178237206686108568057389540385,
6225131946995208689354805890405700178496707711399966800759390546011996838335952410466098129388195089598117491863523957340897351233310756901615781028761049268928394593787941212144,
139092039591462549057908294544574987526114993855859015807342840034645047251242407869233791847397792235177969858615876910167117548618607966803372835238439960340460404785015289313538919703585,
2376118435097119730569596767358082917977853430320386929531927906926743767596542091349791646139448170881159566935861565095388592644907086625651954359481459894863270874472345791076368,
507064103236648138722031210597200219447197841172674950839565557480804769177357040610914143439014758850254109527397797056735449086409249286880679052474238921274118962758366293643248,
186192877840754964358170922952380474807173090913993912936962125394834675149750558445084579029139715808118367871852000618973826597602690113205909065706575555617498222646715738186466296952795435735524385,
42745379174694194253295837438521314480237767665433556521158880993740724418120146025262652853960516501686527437188168132308705609908479343058073226232232214379746229762864068391599752583184
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked24 : HonakerBatch.checks 240 codes24 = true := by
  decide +kernel

def codes25 : List ℕ := [
14405925293747678397182341893862861827560754500292783534489829194770792070644164695051246323982744802987411227537925705101538033380753913327171219199693036417829747875709779513797071851504,
5359693850796243103856715642196255962160976013859366652920084773629122523099000539293096266646935614441713127618826120138314151168908334571721067616303692906836983144220003456263514611776,
1434728495554994349696813030506822771696771796510909919381937253267294638989335629181856548769502799399237998991105222456170267520156296268342891435976262454645375882529243934956926550600082465,
26020012281123774808664314532828805233735734951323985142651534810130476624081979118332656316676941972663382095563011439254376985567011058738358470274367327280626942375211860846971965424,
209229573458307425407716826299311238987725622106887650415246257203221849880020660818226267985399055556514525979179651268146658031936378534950598939096931880159519695418324044462124975395561536,
1723552544055691354686489521115930738910251678379499835738212585854175756493446646922280573794100455073845433645056920319833035673863664844832503919601835308577825299962125547403208582177,
1023535993147972794755077299622757756951906439258069336661686199087307259095053862611980306346004058144421364044600895637747323093089157806968984102418269928481463096384099875394547813945692144,
13216209990045042077428370579072260324491272152922384359633325083309276896862809898915412521714348317841361654325137457816828035814594989557430937999418610652280154106713242088947295727399281697,
175685575922458010587994045434410592933608510760569748998273550891587654039561449666697636604619372363755413269869837114297646102893530213322030088794236519345255021897121160310146635923429392,
13688671521150637106348391412114150225568015276168303166592554746060707036737313676074296929187948031445383134852592458516177747237314254169483875925978703559259539877786360173976995000747004252144
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked25 : HonakerBatch.checks 250 codes25 = true := by
  decide +kernel

def codes26 : List ℕ := [
31492950593469437457646223772214188188332187469198317756410595632332011968423049972409628196531964067174033541946975328935092445777038766988266430712180128428316659408425811529749115984752700007748019233,
3010510454602094622810591555087670507065989322544896429634831978068241904731368255486569788172879975949186688313666243020426534576409312731977188436320451857867527059211724718580291093554530413942800,
183669328409752175024683047274158471025771690853925670519150136816698879914693478855112408224908524882946832993650139528407427788225229176477949608311353517082276461701129031947935412289004947623920,
74545689222501642199176699503300819952846832646001841610474764156625128645802681835998065619166204354844365312293998671444070289759501305727048137113086688941348144782491874144827703662248498858418240,
210373984046316560115840553883104347447499788869395161907731750489359320879912364249438912307554102431259847299542710580305475352222230566732235971988435214068962434196679120167082756353540297824848077857,
9321600809807822024501476570363641335616532750939504024733377236152968624196204261109597853517772715908310873984971938155149426591127432533894510679375353961515075480888284350302533738890000130363376,
7276151362313056478616185380491714364467504106723408070958523499646151683745788320012957228081228553486950387089219657701788503271148849188151839401053902503236600384002792944008879992659369073958976,
24683193888673760928845200745798485083204977890850949075510364236654452870583983394994726881492695748903655578424080623772876431027144731185941030613098648385982204799613584002792442158788690350990369,
740239311131990663555026181508438253274165044509874837889486966613953839517206454574133974033466318266172753970368722127260597915620609100666312357664002436013845694636150181008795484392788823355936752,
6199459282323731160920848959772838044423330914082332929837994407697128445197025785863789264425271201807325264528800286672342881281220999649198428627145367605788057871209147390060583011254165038394968712225
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked26 : HonakerBatch.checks 260 codes26 = true := by
  decide +kernel

def codes27 : List ℕ := [
79177501212828500900344409346215769617979058064589609694922187358729371497998580074359749392760384992276211264931242763608666896110563904546962115920702921412136240806459323056185170198021683079999887376,
68599683294721690776674997747423429181165949110827443716007634377024468046567398863847282036406446739443362111908576977830740203351139464594768128660076676849927991023112820815783904555797331515639984068481008,
230212384201755438445426812503115039361383756276823758200431574235201781542603638676389092070806033454619216822802354633150361633746140489795226748817130127740920768638530845334143531172585148965961813009441,
52480507111366832729018033752817377726219579747720632995157310895226976056005770582840722259254684309856530712179510711097376931444347905710164651032252828407383697737999659207708153353966073124880,
14190799437751332102691960494257136772888639801572248521377463808102647610464756629443911691057015403311425301238022984731950625515842289798107133367807884253944222169227617574997456162725105692138524656,
453872818545984642071768340614397197253668296256940197249040574233028938935195785940156130198374392291605525098071816642119441487722290102075461155388072245286608872022077547030019280758878552081720732672064,
25926521649806007433633022182745846319949594444971625113640936688730604481515684310620636570041130812049476559321674606341335227084115016884400413432322545848497639857294576053835068667319508138632377573190951969,
29948613422068467466278155930864224857998048587124224987684342911208643649994365425725935547075397590444860210488231117860371448776237282389218004031101307188767561696930285639343641365622046451623266198999024,
19657213050346428371068922532430393909565109916770957507406734468148760203539189854052827725831776967366472577028560591040802058070875833181816275803005634997037067593930230712652000726882423790007518178905284672,
237918754851448571179959666470579531371595029248988216777044847711427765439372675281398811210842267166500999087735330280747833499195725745240811376625100468389368061185050959383002216780853897416619856647709729
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked27 : HonakerBatch.checks 270 codes27 = true := by
  decide +kernel

def codes28 : List ℕ := [
1695698880107934214122321888182504273869878120763784856961320405953415343635445555854171063578079968030906345930191931042420919059279109182181857342535414398602553395743616236320213178076148820042632424815867187184,
263286375733470757840924254214256581051913423622103552825554298576138388500991070819952254565663766298659150428607373352425257741662439838459462672356971785443172481010129884844483215697470356721917339531893159306273,
15234243469867297520642685169799188659754956202994977990629215742019702984205250404934780367953191081620769071714584587054247070078759939005236963217227576447730493157522277060715188002238280968539013107209443344,
6838178474731239442571457541908468273246539045275632108469453495637118213821352259830024999649921702694973151679598074569271668438865017877758107339402396014636301897213856139772808806435936525787158306344944,
17354284609038539753754348854975965387291717458991535538329167923194794933450490606938068634125485703571324290834388101268412032102832899853089359828263658202161509649344972381442688931049154586925752403863698042393797665,
15090108239779501388891180246368662723096005745230758799047674254005506657410719608053434786046465643362740659593132472695902703258705944146555727028656965754622791863585043919351903021620232195748565308381200,
59833232025788943772834662423261304212571510527290618703605780753123240050505822316509982803604068040924322413305374574901724581790202117510432018658418703419705819946314165699267018366032761767843377440932300439146480,
213854759178520273406013070651676385443281394923622408338399340430985161006403838452624432330823219711882000424585502580944863327354060569990096689874888044401056277170423963082978906393323789360930043469902000339126181952,
1050741915267696079189738654470409755018983485107488030036233535629452233691077141263275960940060373480656213121926703774004946906279307167558229519828851365659890657169629530227262744755353916844678920112816593546040599585,
14806805657028696506067315018659203394893675189022196808376146738421489016557422950326016366270259635189131951589542061383068175960315013665963603717466836035370821027889749397825571549740130107423267072701488708964336
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked28 : HonakerBatch.checks 280 codes28 = true := by
  decide +kernel

def codes29 : List ℕ := [
319101190584774853765154297230407313300790219207935653352919508547164725095108146586058938232911328702060674947664929801832965974714337676247604107759558821801071394793624484915599038594116625392192534369564392178834647929184320,
335640005632840109119733519027597146887319597606687927892689899842894072108947777849765563469588159403357426540480431601438583322122258970836954363951266720402825049930795794712132882858093673084235701967821698262049,
59861009775472664787793889400008780569021078000474708551502753009329036232002145327058639714859542438512487500409229056131033792827686337982948975910050392293582300308453261894067933636760108693868632352599614352773104,
2549979601890559712361149163280293498886443120308843516764036295435728865728579327408454998450963118305331329273880595997230558441807159281784005502815908424100038819595651261728863596140115090136737959938323421633893890258969633,
1151941889406089623682549494630037272384295694306075898922787829746637944401108096539381517551963638580517702762242124347901461762551522284220052580507283771485619916004462513645819640712622025305727781970939017884601395777083408,
212235529627200120167770276774428763576785968989263490664916028183789876365725326925757629534084966053400119084960315479716444071890935186747727227195366040432540904313390531655571962476171265339829678992151149399909610803184,
60655945493548443721704921548420989891229058375713215646941456331093815065089640685284815340077957734990244729759851830862277303309114282415235814689264165656896752891907978207144675211321566610785132323964115867167433761,
17287454714883190596727400425396162446950368483324110462921531982407454790321410123297912549725951221469567179694919068951526956421406430124208568613365104921906585712986847793052791541245633103564806449936931461136,
1443316574921233777875003437755879520180020021788322194854139860778934334194851792660520300423215437335055187777856186010314247326672880619417702683013024358604412472248465972171323759792305261885096165766515087599718384,
11380640340770623799866809169439237959234220813864164536032051324767980201481406011815082436441665101395440366596545363669481977977852009521433851701069664198547410115296243412091052127767845334595167136531104753845395520
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked29 : HonakerBatch.checks 290 codes29 = true := by
  decide +kernel

def codes30 : List ℕ := [
508240604377361185620700779218054269029687198036204520598191038851280461899065435422610440378384562999768101457890791693856075794981989343780977401262285213637830909705564206362482954319957847828998763984163004261848467879519265,
4565498634514710952086350292262148652481097665382816496649855025529358091052120886085940122672775926080070297914638381269377328841600421525986767797848900454672602037458402755654406556233762123502587828992306905241729514767664533488,
1024316830724452081429601466827276492692409115578721205053019562760291009029550154791197428098769221780171443419747482027252621048063508749626938225765981517617455498232014459577814734977159807839386961253478805971357575016996928,
127214789388083364842406255880762927617062502404166601757255048181867704733657560246876611465725645767995827796588407865499360806719144354040520519594658309856446745631610331227803255511547404560653431428577058091959342591266045214588953633,
112547048081912721100321913689455050856241729478217271206482844039723853158418856916643849255164344967257668237454654729198580075104752456144069297742755355640869493355991408787229104688186172456726442007598930326775451865072,
31374590181926084128055853282518618483439198635787071287326120768002209921481491767265977856781469724822265069188537803217555971344168779023430816362279119784957072573031182476271955360197518017729225000587400589025692096724409066529,
521033506539546379354804576045537676054631186858636400405367583063431646098150460992112162076493377565938865767794595220789995421213675171843859768659985674711334204827716618598894791904080480457226346919125230301205541856888199184,
280955590128991382749422059434810293491584321404008140363630483678156453636619112560562830210532542142424005065630892001867643109728706814000443574887564653677997384965629425856802550099741634276650432173211321466245091984982134768,
134337296892832328018563607275305174469833691078472087340203392454779830071113041789226066601037178502783940885911275216085921075747293832456427353819978591137514853164055024464502449539254794037101904326021705032780711013441142334497,
4979773432309903653642574748145053688095749221636085837028513341008663454171265370129678401468264022725981570494832139299813957567660794947185258728296991954128063783129493866321182757313719491974918692435741431213567966859727052950444048
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked30 : HonakerBatch.checks 300 codes30 = true := by
  decide +kernel

def codes31 : List ℕ := [
19594311112591608680127252398922039259128708086806215960216442967522299624914798032013952566499122239429482554195029156439328620431985450780977230930593768852622272303506404897088101302703668640452826652160147765100384330714730083224899568,
786057531237550799351813224670594609222234600199902506932166796557400006657832598327306455598588857147677679458152664393185032871599172002767423350285615107856536625239953814407614497591739683988221827672658491790355819872166469696,
4606394621722731347774605040546147297310538826491650380151963303053912163575508778586656771824840214224877419118548099777001161728248926366843000900805345686519710618850016690050738989392540702843348091840939954776061544507311583683617,
18639772966491202173629281313475860668344156938990543482339911535971535220434505115701173223316591300656445414930824099573645016653143807120397421968725525316209493199902465652406871204852329552890245877171328639144512847575240688,
826224889135960645666451592913718086867651080339906879823320230873533603129983126413232806165960450215435357882874400309001265678197005035984641720327484762211419535730401701640464246730874676805041660263840929633806451023451200712990784,
9083888237969885162922343784682984330295758403879054825582268780422112349837008402405792487892547265731897953587003132525046140304636509182335183777056430513313479092710634226373946989760111840664423423010783526635639731086415651873,
19730295992599813152786836810923079664924899743611043541281700586386782731701750653377122978746718449427607924790093911134613764600933357890900991206713972491299515257924173686186449121938233076120558275123568172621972448497579788019421168,
30486955904979863430167762055752139355004292835521064471071166592668011741330519254872509371649467399319499736655057210768992723208197630700385881748031652793001280821994504582300250133295547338108112223885586504681619717741755318518490145,
2405798795651834115145479371438683820324098314763896902437607751324351997779302333424286877256604694907179605675024874742038484475700095701509964844554665796630896874366839035370876887320993114618635205192553201913665319165663185863429822480,
21348579588735926895149322619011659832322411381158798871303754087983319678734938679929548079539737844901046409670402842342185898468627685918982788490677299892011316353813935887921849484123090920093846185779993345721042149606466364887024
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked31 : HonakerBatch.checks 310 codes31 = true := by
  decide +kernel

def codes32 : List ℕ := [
12853918342115892199730141857302836850911274293019223832232159637739560319157347478029082677863250002822320004098956414793026868672618175752297059080408680187054880575916383098764523118657919822872422406029082729878322663486500660972692513,
5589450509219055779151079171142201740409809941248431880012060541815114833421466532635524976949067469374919296724122316460326102054019500549150008063039892966829702874081343569268827486610765017797105654484399743756745586936015275375433744,
711986933607024456764686163829782141951075284960641623031327943694303303334707811966596607368950056157519114116780134741002057328229435173834264665331546749271411849991784610797090023615628353757173345734592015398496373341970433387506159600,
1131871146464868749838983239309905955548484804457075261269125450634735797109937806139795320095460149748703677881794864493289811944513016506694598156138983740771774488951919751692519642646383679964543934358858985855748670264757100077120,
128246473875136180367960816519179434408390378363868515187978078638548004587637035276339879621297081606369376350620839912263865811905721103848158258321799003307310627600209253465353417785660127767784881461252512566563097201737531824694495933391905,
4957468970160102428567632422022210450479070585642202157195162366811504231667865369181763463366030133507122200809472598554927494321475987673900434610942207111611204058697500730087449292554180594202758494840400028015985061962949559193686000,
14048143984345910913661516390197148226675978809705363383834503880794768875352161656542712361814314455943760927236565243327391849637251236482034495469186986957894259766819095853686942798480837036903190673320089343347042810685445783611967893969428544,
151936278322519743513028874144220576752038307964195883788408857610013438112239631502972801646859891102787990577095996402289526429670026577965200551108690376543063333080340726551407737452749317113342486886703784105882336509042949919940139069235815457,
4523585567222360457131134722324760456658212801386259534919650195856523406271980871911698886401648550377648969470841811560352882150066208756516689728831425567431029087503601885299769318849785991570148760243674751763205849109530881284702719984,
2400141971333258742526474676223646288830447991373462217152512985158726387420300742718203068493911583745606827925485769532413736333497565324503498207000161416637794384777075115351187180003257546126173344355316173933831758926815785622861150655025849377
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked32 : HonakerBatch.checks 320 codes32 = true := by
  decide +kernel

def codes33 : List ℕ := [
17679660017453324748670144083176257705166801719721400539726174781797867408006376863063893853673077284830644127027585240575936844808679476728228231412612783355113535039444647796442326733651408436901113759632439997560002761755833944617490448,
4689686874771636532823670714605416916505034939127443296382322611936505388717333695483175724560468036899395205224416743936397965653224303453741759414598965671460441421534916849485463911965346217059760982113156422886244377861025403107496120934533296017392,
669906509970601493122963608807941319876345360613050354009308743485007249755315046993874588290111884737104492352238590944564779730444819813466013828539906346629528919723217606253317235281600010842302787025894707215433989088589634291731811354516704535585,
3948118678529988640706049681336637393745345629779901113217723862353776991967013955622623640832525887997801430804827783831476646558520249025724165061731275665001743684780067938822709352603068690351252987555107956079926155671463968022509433886736,
171918198140827908588714013294067430931536629792994441091865172665033512777756854584207933251354455759459687594079565785818670130887897759062561123177352660176623719625105275702973727436082463421474459725181009564647311619331586419766789356804624368,
200303335071409745194106601207142396888523890233419883047427045821245321584689184857109435813031769223029224843970394758877673378242050547425608268740650730876665589725899837969174384627571045584944901421466984793096703408323016838422294432296067136,
60615314851244638876790848896290384554240096403424731062952879185508799527315936585632792164632736477046146376694202047947762437456044633179180530767067254795363074825122475462247150494575659329608726374202723036117898815136944197274454829055897589631706145,
33525129469565888779070340773612840370154245925038305959867815935923310921726063084049942109910741353711097414968686799219770575889073410189260048569784288870134056288330363565633174341355399257579532150159923014334834126014951890575846057368733339632,
999432530225876771410677602545466718666618242887977841977482756746696136772862463836380493387458545112062337417719981636898685621121274834401743505474712271900651749515340127086451427657751083478721142933243335643790057201810964943936293458153442436922424583381056,
6638660456965667623671860145737506410324530850119085218597147476850312507463608349087076869012299437301466510669492243702904733670192624463019272654858366004680343585576975960697073704373073588136986823176748875005982498630270386884674133013982897185
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked33 : HonakerBatch.checks 330 codes33 = true := by
  decide +kernel

def codes34 : List ℕ := [
6347968872481045963772126592471040989218932779894302629532155012055719747558365819580722010267731678995227809575177696054408778375453167156474725956939832667258809180463835528010056725981277794486482470272163792061077044068485349876274746116499611084378096,
21120132436375905466160270386434362674767072535098148253126740234067433725477304087625661854884923919524401571350626517282155256258464670590197493071231004565219823372763689797146153277251232443863736141314026405280467518799082693413967624445816520772044554576929,
81293318764687419619252970842574676769461509867434046939401407748294836844811064733864898464221977912016202892431259240470115457881422218837888573634919926142661675676550413473114708196779269836407651692597013458031636570952534298622434298684460963163248656,
6145695069428776336576148286581492075721692446429436434479843035745502990437803844538560236622123630721645007320516751540587341072629320371215020688409813051705643282083283973156713884120591808607703719024208919782976030170052404260881049388546568212464,
127548681055397956647886302059543468730246766802788125977708245848271934391735596958000002395321292692527374546345532937135089336789710575672104625104703218343853667815623555162987921045444973930682492529209945451140569269571090116417372946340116159830320817185,
934950699426602142083848364584419085143971044147203301142907965214372563021710352714383159084720332831137426895218264644913287088070064184290851494679497683999346628556226545038359225429838480890589527161609951402405349429919647229791806362136552118288,
2368342002516948895993732823092809517936361280980691034350538688035413615983856935668206649631253278320486716341617291261749789489383341629494127708929013081585461729746888503394668977936756301583686278258036075755645133203737007598029783646638978536949488275440,
1932977333474866115425652830323684394972650242427365053745799536698235089601482460444239044857656857699599255254967573802055868086179882964871498644548765279920203495932896613363626198502085595755102104460050556090909625554602199268685581557458263014143723843710738496,
24675877364254985236498431642180494934919101781412240339882172871000614706123165515841137100013672095542692228564931813435186353202743857860426428612254849000168586558425421982826312193907440618537452395046882997694105703845682882439996602040909498967073,
7236452370984480093351490177721313306510429923008951149428481803934664790783318635472307449225744373430710450343457063818998985684148744372685089262018707900437639081853357050811602747827175166612903456664177126415661438859029514030530199935345042137130858434544
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked34 : HonakerBatch.checks 340 codes34 = true := by
  decide +kernel

def codes35 : List ℕ := [
16354278727653137947927877870639510963634473988882200651420586317461114429512468997040334789235917164898159169108637954418053562885523877792088205387720586845689569019382884897835170968755851437418658528587625792828957332608368017633540755167391086111169814533365824,
9937818619671793496861486451607053821877345533436575212309871207955585919294301612838774627271463168250178349803115868743113167399034417440592624767419096196341793533365249762766215505257040451272624034508427557076399601760727149371218068131566878255049227658273,
3617085888008182540897956083309992164135552534163360271882187375370462010032915435515063395305550076999404989315432476373004874200899765236300832716838981797629413926484008345071787585249908921485582230465552388368860507786092816813031093977571917996509304442864,
15082331103254636166386561607906745952166435370828716408462131266160933256972645130691996341992716268123428235659716644567027922122122768050846765879461886586240755726419751413476769413232595759518461383224158793984043084084519814814596531141813908878691168056000980001,
4062174445647690991567184911424836092736236629369027058714293783593406226466384094360239244213247342909012824364776984923583083713897683850698637807415854367772258331761316537933156011674964609693536069686536952737878327318608889372560290051702565631329633050794000,
75257917345138481816269258437594791488967976497192064734177711490765610300580852039038818148639565717569864356829610262526339664786304299277757448759411798264238107588563060124138164366630925825520011882548916918162764558254172079610664561894243135088029236621585928176,
25085206648840841567572164975957360112404906771198980283249526209965857253324860049966161942614444769428923334490225301330929610367906058136462675315180378328023005871156921356272485556600652018529157300432363681606183496861101607524401749497571285018926081748282450977,
5512775971051047768975314270972133300025037034223131626383548741753419842916891732796322478253187728869434486198293786777215125393730443481336107337768251308171280327940272519719659540232572098183969477267245653145428929064117470950984928525013183861870270480,
216231915123543202657175237816956885242427777934153064255829505365110839935685147735969034641451166407550171542566614977065006420425453901117614999237726770212447488841413423500999572527379359849615488297639673318659998990583395534679677807587436339507467673448468464,
33689778215840222607718169704445311116736091033830660547032293195678806228951319679226023248080388095604813750570933834677955684359080480893427772070599613113528148607814496988330198577651464184843206250297483263129751553662639909413673829775354934482681597326970708032
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked35 : HonakerBatch.checks 350 codes35 = true := by
  decide +kernel

def codes36 : List ℕ := [
3641924957057605107951812001670805224645009111942918590992969314986984841527876721808674026806914128806416998390419243182777454228959360756766192855778933718417697144489423972769096132587982442087751948406058487750688986418271738560247037225659541821168436396118043132978209,
1233460380229342082536180558966567261443668914270569290615517581599503294824430983342322669798757660202922058400230758646510105542111847316318779893819470258298094379086066947894896652245019176787012507924825355285900909259450461592811839313475259447797014705889857520,
885686634993335615045187316531459047970636456131531994773369846107261514952907890188313118416461164488381971642716810820628812450682775998054501254092082141931062911113301339391923276308568563757979419803271515948735605164553835429083530668806158015383070265440315498560,
2508870900433603729331364440966593406585259734601295827868789818969832409423584151943833777667105991399714285661242184593440733924013602425056140176341902574006752307491605195067118638102768317100061800544584958274296462758924742270282989617460203504210893162364389103111267361,
183456960749519789701875775009480370296303998898582658387088640082198567678802359580138591414256674172878872578296733443731611354712594951121271704232699701496529114594454166373050583634371110711199167522666395628680747454283539088805943968453569941507082209000527473135600,
14665486254516993040384532074017171061773533356870474207968234247105535483005930685050061102685391411807127114509416168468559851306364534466855842023945217234482381162107621130617394846230542266856237931712023066090434129230981436392565968195930044081386133272951068625469514785,
11201572892950745854197689005655970357622271575178160639911073099696720743712418584919383752023128699611151290540586795055646833557377577468739750631347469995772404137432438495538692569492702675321052771679108259332198337239247522177792719315647527156544334548577854287071123472,
774285635324102284247717732197980874641287311613890636364739631506946169532167830749098539524206615012589871688373579100749450713658679620623293228955751218672356526694191271706023441745952395171489036166995002454665914108275634451034016046988945307693613903319568054562432471024,
925457020326278393908418896165416869282432017433761737836228835145737138899653028294072622993867503577064466217361593334428783697691802807865160423283305664953063789190183571986954352115366367697733350185155873744635451337497343519560721653464154997021768881383083810346488327081602130977,
445216426996949410624114571768864341692847283061722221212575127091341216504168047165770623345321193255165515737514819361433825043178315798673710426950592616959089550285233901123709271392362997648712851063398795156344510043284850009561749804783037810268767383335777940205467572240
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked36 : HonakerBatch.checks 360 codes36 = true := by
  decide +kernel

def codes37 : List ℕ := [
459153816253212360567318682936093406719455020493427154275912638605149292142770510294991105357008131987101512306049344249982370452042574985943881225973163408889312986011231351508524427640427493459656860117239819785359040881416455687134572027822359292765779813895437799408,
232574895896232974816086670948024502784280818090307004102303007282771372810479457058155189995908746158445460340421248015473542434224512977800634529072568972332175304605374744235693379509934436567786365010632871016120336774520364654102409361991122433176289266380778065719058496,
122127063348882054775452600788338394918075856103959061397813489863708559917217159036350771250308161826569806542628133102727931060595646984106331846254934639206979496300234974531194984615323770240401123561869753788256442354053940850130995493508558803614382803092476658596476564300833,
1786481193772698385586549036290059541518398770763324667645009316256750753298552057201513651651052454488377717968816646422667655180646732054865088834366820284920200180318554959832437353193570705082817657143354985524126446423667423078599005070650088785904694639251992596464,
113521569530967696552785242967722987744347277878469700627556877600297879734085307331696806753853883653564067080465583738281028849536516869705982638166439957584265274131523012975710755920842864390240810171735605064406448801256437989776260861494022076207888591104086323087225249856,
173276340843426224813814002290811386604040292326127560549485472726648553643974828599869557436199175910693304476843589172131115671664841363386069108942849020795026857245460825327071741446665445728990499833572103462787789964442515975986440808639233814467430343124184382627466029589537,
493331961627011527955262238584711291169102331041385458050964851205980780305174895451491309405332163727234263619478039751498342179862348380865551059741875346264398178192003520545387130722600115322349615632580158576036710671781120745915203509180978266541268649297671111127998648304,
1375598802588341253182048649421942967986747631648144175359254662104903952763896711662999179285374928020097403698550159008969547579144288267769967562310634048611986158769012648934094670496109375121817818151891199480436965567926378855530033682954919443988071560744977784971460767022900651041,
196476275536015952062041790457479416694997340142680281423291925359619105169512663882870527132650707124106247157325880277884382104368267143511173060613202487378696146170757364148517838954758502968049157243365343174562951541797566183931582507453499056491733089027311611803036536510480,
435710140057337951717014696961068308755753937273164314888877356240272051372957007837444434111372772291118726462607972693501858257609026919774109833220532625947238675403465271806023796228746054428339903385792410697134982767629788120336839329405708715181230834913671657494801218544848880
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked37 : HonakerBatch.checks 370 codes37 = true := by
  decide +kernel

def codes38 : List ℕ := [
10275821986816677161042984301014411717999353094724138711868578490583033332594432441244786926984183090102348944131934432024521128123712655016489117622240887377180171679905024430924431919397405099575601513717646926654731139841530609453729112372277234633630442068330307975319327417377,
6051396475137083617779138988534005943877097910732608056106987694215606036927276583654555682149663518917533341962908136680685493404423742330751095557100194396095307423379610925075350165253040324478590672810985489514383501601512537442488910065677597948195123984405346609070664610964379244560,
233508186270800997105751942570072146324974106897829421291404272216615029967403096972519366803006947317364271983725087717831558999839551717782895227173415556945993802163509218874935503658828803846952973434815581864077668268495939101447261955046345835899620974506149148302282812493386469360,
1421099535353886170179728894859425932375089860775604809764634218376440826662675019273949739959152496114610325794062828814321326449281714561496091425670305856318591995043846365008091432306810618171315951272759934533713210276888337601654773892282089113180382022140509535493522869108473041903680,
182564272351186824938807138119524049541196070450765462789455274389454976827428184878310308137510952744323455917763447783323075771699410784729602658759073833012700332328738102471764054836993368546244251948508036534720557884022691713374105098515465645206369255326624449221716024768306549384225,
204301069027375739759221749802416424299476821358518668054336624275470051074655849045183288994496954604848096947246158695693069487061070518546945487395730981271216000377191697976474206047441993955436786349915331530522865920685746105722517697578285697718377822234770280473373270841070969437540336,
363869091991889485216424588520418154154428643245480882363859624929844576027689399183342569825823262195105404193382299712549262003721114272318927792650825807815223522817648932988945568434440471410866831742572669392374352257732560292836185145334350899700224146111023378674887214734710864548061248,
12768076579723397655080143104043265320742471609867589926237113593203332162425324887526302016215707668494556326862454834704670933416114228239636754028171775198937203793338132570842100859064566455540535521474201842435693714935427680820336758068069494769618266963051890028489680660494977287087137,
121691571874146736395191590249987683047664574741820649033633383285770827651273517338095524754467119246280920983166704426362861490538267150236197397649217926552517521962194572436878509519743217013372742607489248274418523200985291934667432222376233391142606775909383407735620451228142816710640,
2227196383567784364850588106037269692459744540769729780081861969307864328651366780363232169925118459827397104173161546419078560972208229499372305654480130710015772114629384674642943670127918011472077382072165904427419505796980828849374608171909082137991698049810849371081244581825099425881596961
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked38 : HonakerBatch.checks 380 codes38 = true := by
  decide +kernel

def codes39 : List ℕ := [
28062503041234928804524891119322970628947788469094183704663253786757138080027762231788157494555453494042075219571409980567305158936650070927525559858121665248539676913545791833035152056336337976221067803713069637899136246204038038870163215865172182925880298613393292707552393478952500544784260110352,
3389804094432456483086084394142376424462741560020318202020204066003293454746792050855386322572345441130645980460165240639185165115602347095321236459325384223429724127203604464863940512235347523767813809686266100330589179926862485775768804281834084835700992590570613950613950928767286244265968,
15212928281599078918435521059614299689838499641451539503097274373045716887213666969310454009386750057388862115333067804313499462499602007249343501753905111267589113827830291528899180469748341268170117378281578706610247057237227545848382320885389954982473970990562770632871000019228034617910305,
970413677166826895197952897357498378365276114359605968012322448659389247773049621249252943522848930281719167132855362659263655307688238943375775229636212733185266657341382342314625872707633249505493351274448699128020492856354522314630831548606468177770711609354303342901992445500984242525411344,
721747969564548553567718135047012035135252367573102429166431929220887634850099827910558313718814966483841108719839885235853367178044326523081211893829342331968187745728630913679481457345043843989555581681855091908951024228952625626985428607083692320462164108289688254281858169309493918520299504,
496434941551875938352084133210659698374046473144543109714620691990691469549537900076634425978169255527506210766997087661641054362082099402305082637750490853113833131907019270466791979181538184257751568249080479242213487133051917472594741546606303723062632450002264210355419401773896051481065939008,
60251387538293662641720384147143465097043530732982164756946294712566207586752792145836615081343462573837878383184577340492804488836734203580889491485387325769587869725843535472311119189544302497470517284727016412885110045740669505135587397654939797384385337472374198349136429351593679682506089505,
42840240221561710701217573540927624189571219422982749200689817739969846521253866118732256496621995220019562932375512134326553594456203355038152978185246707875104009864542376303676514825893335532323949934077450394420120018545656730149787471486386111231123494006066292546553421559747939853651952,
526884279253033186583485103609131718596980896299138524558636623742609959248260094363117390960044670317269962383891235104393474343645248315449167269969794559226681569177841900632561120752895356027802973693294998433853006425243901914790651668462844017942032720776605744990576924048380389887053711481102400,
28391624727437621760325396627073600341575410828809515651212019899888615493236092178757528062121126195562702144900591472473874253784532996369381969580966436679614895813139845524372222467472894091866847326345184937648701295832527043275411071174743401593203117115323868073264869298747552188301085708265245926433
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked39 : HonakerBatch.checks 390 codes39 = true := by
  decide +kernel

def codes40 : List ℕ := [
20626491351883152824595884529202522676884670970070578298322972956332685354298699365431376836961713768481806254007081192609913081545577362091288531211866213175169189723970876591480052866569351009888225047117086743695834657846792379369214455415428541167471708925341894125302890311015058416377778160,
2300713652310080205553975179467510847386345953861911328001499936534803232263906973026751288952529418231425481076001207444471140056880301548299628724647048726343776244940897114130243951530790757620017193458936285009897539719437439690141368672261070749158906886581587586294055004057814443797771617277387809,
1535796534005069034115589694120034958548526251392017646015539582478847037786924681225080137765374388402848229122330475310844834460645389600868113920883299882131841281739434276272969597344850186215241666898790269250548285024990564818434257775441228648318692900218893271962162175535844898227680679952,
343651452254378758783345975322661282269124978113985870397852716294889581666212432136983683903464837753841516436985063730898003914808019538406914741739904565023767152026329773885426431349854203111557773418662245585120201732943435148444473341348568585413222151866523451379606727939376026521535679287280,
3471533313776477979395295793653827476483591485704687043387863311036208512729287605677407349685510498430671607815794486296335286852469740480658626975474918848788625431042516059371986149982481957895826799194883779996012567323836308226117874082469666317124586848005801944549345935816067134418074230247378348431975457,
3842270653143356606448722760056208172867861671425132605240999068962171129087169793390175375173830019833170810767890351497778011715587820752923109172676008660136130411881321771284188327750873531379746253199505076243756642552444285316026861112006195621317000605873766596412952966266330995877044417435664,
3965675420464203510894264441471083418197886882811380264582693742190155741965265705806517126388726821317469503623406159812945706373231399522264866643992042356525617430618852079089329062257439241610912838243809538062361578415529173387455979105117375497308581975526830651296400059526030211529730684541830771494896,
3856625496601277605996423367284311879869472050852240389358975508422281219290971106052813671973559092409240791100398938619234321918764834754009427553810672389727499668235962848670364958847341227627540506245270935095586020209706542890783518074692085553592865090956044150358056697107653693968267802160412814336064,
551074609228710647615175589284984347536290381543689838122907873203243898196630355226364575202790853510633750096259452937029058000883595503049075779261176952766802536411907357751438419405203995844145203689378242055813222384380011770542177024057601733475491115292094301200012991047637454874711774228495914051331105,
1361976640703835592665498706159627094778000129358951638393001190376015919281159126715133663750161830585675056610139455853095908112627535499785192627281088713514963709744358318447814107684043968725017197922087581230833194491028348782792844621475504214085018183310876425866651642539376912024983772844016
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked40 : HonakerBatch.checks 400 codes40 = true := by
  decide +kernel

def codes41 : List ℕ := [
16263016010028670840120155662702269295100759573958611336381868266271408407146301923092514902936657941443562632461118112188824609876889362767005519138834985945107739430573715702602869571587522721378014708462231770148354272481444077975668999811484369806873983002381184079682716616169486370608464199214331191360,
46735322180403877567618721464438039162882472913314623924406230178458362521023575419512385276141011136053085637529653766194190137421753250568924347729754943359563029339468909552355349906144713250832719039871293429771424746956641877653007024553401664488872448714995230589804236750921348145893473515527102341301953569,
3801593403054260137464069936897594557708320864517459591479494258008887797169836518474302698987811791520587323118029169331348493259609741469580664581260624175751292330578080778092597306829158443368790388261056213918871968545926739253955972961061186470936404076398333096281097426329621393821493325043044466662856183792,
107367058901896650105660241764375028629344300701906470926061966778744941139523983508562174102505313880915977749390670635629738193063954293185104025845253601030498652853743828656574475721090016427766769881406233289766610369774242910894799530803647696571854459076175995235270035004171346729561723506739077166267442209,
1049555081850765460253101688012554524300121435747110303883072862935684619354969294708872612790644003827918958110381063859911162879438246952013219060649038444532762542812033966693860975618524943598004216259100009710156143214432190120964585810338893315460975102763592240620586736629915432400995999837173891988641913214992,
44441421549986206425302746099573111778045608122678490414015131249779622232626244934055301859760401164033666896968356155170496754678086224223214754829894356291782297228436180486314381968975252192972868423092115515297853442851618902998034815669923581131105588632598350034481099332307980483474597208044086480880,
1121850968426525505525884563449673642587126889682409465982574741888193935047433920590689941973194840392269535346155080096428193992560368767310029614644792639830765888798470472286539952084063861607794147215157284309226564007098888047120113091325077430908978929204370747610625389044042832571166766280621876274340897,
16912015373164731454989189388333808155050649216193934485028260386998912282220982279156775757039890379026400071959566379770935324792324505663297455151381745762151266462288165625913440816654825435299048464498281411763428651865820077268321181595765708134022621572469414654025305256856239788321636627392757909243795472,
22405206013073035942233855070758619538190163991343991079232717798741460420519187924894001755825033290414641919259012078069477798629024365972829395456016672390461688111988449522588301727124738555385177340161589860429230991761634080433709108696379874327719352275010492350482120734091748920820038341589789909700592,
59501316494451467362355319994410719992837541905418168301183204420937291080141475014069619022756409332991209764425614272232911487229659480805046048496521757167766830709687068902491996418665048212768939487787047552541856373862652963424075774929586951444783382106523527130271236656291177134419972956836813180348522560
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked41 : HonakerBatch.checks 410 codes41 = true := by
  decide +kernel

def codes42 : List ℕ := [
12250737063324172635255725913060138749941551775651481094628796837033468196417657517689213046639243183040812523342788071282632798895672321126878547172079123422454254911919233253625119053576545110117081842114324104819624272751620837411947348058110077256550690754581232522652172163116819838967470115346165816153801253921,
1072279420737202792034091747257098773692715141255513769941824873025776987525580448999409755422429547947301035531784461464812963735463938733182765521507210352626084641773414700303635914248295058767944859019598365927274633781049298580429697455130518070473670758616581290214944053442578526535203673452525051810501611504,
5955397521867788550771640615328406152712413416355341074602543479991444404967791856970503875978264043471110384439634081706868399357992578138608212316566368953814750212911359498356117293026955118385358392967889652432383072712919660513872138512712873533564800889606151919012222222204420272564517143870958988846912102464,
698576503173658694217453965806937270775041930807717880463800327908241759174353446710432823154333695736237553927982765525292914759908294203098195678912717626018682419491195359201767051723584213629158117285050460934729288813203866677783428535439105470876297144048290733377838002356318803597583294219421522855549200049377887937569,
67800226256716796506568865073975780766301555807907882616724838998320468659689049156596833183793612082660244786036534879550561624405298710882326897745180811575587669779168251276724659495138476807519823934233673115407935316217229471726632912384063219159902783837570803801446110066054053307005077265165153527345900933104,
17696255155620132845517818909316836976112233039095586831521566916095746758674488073672052289544289524396819351485091721746565285470144913178029122202054138994914515914159276913502391384558143979237157972791252345617071536850729278546343383097596505283236673132529699303753796057492938788689093693175072116716227851235125961761,
236419197611114133075176771408949432835055001306635028955795558984879578461085365421098249235591584604990878132501687722382637880805704723067850968347057723427452735409669425408112395163506651800055064119807724338797056086424876664529399870525606424755058359010502639284889414145710024368893536931807066818179717138454544,
25209868802649017885199576834641701061979773953848115054004696414106456923677692697231142945762888402509485446326735060141902824291817484092507969494723805526716719080215904716505662579782875226056663375613022978672088346501684465398885701927759488346639839260115689146018251814577189364247151576367608857077531246841840,
6129198618355816338671703313464803436263346736002274302497448727304130244523759318876329051469983514373940880513259631734705344681873411556475393894580436055622665309413412448147137625725734009450657704317484877803267026246668726722426793553246227988921372303207249735205076696201373017703517133336968752815332863641296218170401,
145391824769701239484453304418132849308380522889460563676225917433268249909469645941560655808107330452741278287124676599858554928254809830389882816466103222967438128200229846173496539016467953184392608260206679381014666320320766024276442158782055646163176927085676307810403381035390309864633775617473810365896392692970249230352
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked42 : HonakerBatch.checks 420 codes42 = true := by
  decide +kernel

def codes43 : List ℕ := [
649849402950372323294334832899329303245230409298679029892125028666476517636168824032715400369618127997405425768061590347222542428350466450088765801273384165020654755255189996271807099038380549155450128360057939302107260842992614599614124921971433910628276300874269132925037093108606775758887248581564596771521286128,
11115808992980005782657345459137088437721822368311806108297171850053959230598602446487491596416492685068559297297442546558766443487793738233397769642906195788393511921923629501549494427200338492687378260310264868621266234482130185464400786865149360026257645140178979702291513323929156771855071199852714910924769277416388293156928,
153597287624188062092393186962866337544293459837168337082980410959332945890844789215127469059142927343998907010078771878139544259387251331132321681657792094260887540711655532957885229187421029191771229417542561022968404589832919980691195968254895762814603056447875993740387621945925366640707966770560085597211495509335867423482913,
42064094597339921033790119547227602730628081592747618378348396945084575495669195079306246166774175943816085943175297677330868678392080965425787024455177151765750791335198299827621925053908169441980878002719371939757285119264348402253932110352335462926677658191781113462104254561712887383880903734925415254863333931035876960227312,
562907414292758733787642250872977439096471304988090378556023797443415899491518036521853109484143451738018046466405774781965301991856619699881844783103948233434846902180707680439779892740411870281433532987631140951659340338694193989601062469667373924098907047656134672513441289787868199190551956529992847764428031987958869755493474368,
19868529046845005007944345931143679885029793839381852807009897206949642907420354169909631091825834396827918057115029841777489768347086502187786206567840644651218456627608027014962133745976260752938558700061398149639476728956672119966675034094208947308387898849981295496589639657465366792088118313606442845300932064921790988637201441,
22862868194760044978125589178356444524689088967679790617604203699848630342048846193804156039541995436307346696830519429726322587974221810963389536839056415439690190845119702694348838920580954668725468007496344470607552016473729201707762333155852023741746674454039652354844985332323703002892136218188649231863129147960907441820913648,
3691693781731814708716533083556326633932486844431985303993657944803617751193780001955389003288758123889973984983147482861620359893299036474107391723596516035004540221231989658409957829709415284616059165620397220752948819378499933387021678160341003418111143449650152008155001541402251227854683144383793049562828244945104138244666893083681,
882255621091642233535334911866750361612858453997770821715358024277940369075319565875806461454206781464149814069539950741506423813195644311280641425989273098189977231542629146469489914942875091288701975135718932673746377613527170888577046757154071957218530817250575637897376691223636646045870691417290734553999838659709579351103084560,
13089265301622616828001658146727370935298314426784032904411315047319704939079092415203824390034154363236955461245357987270514497756400089741726349757099467207719667959695790753951263193182778973088430070728440720510219822389324947029810845281711336634621864045449677082791300886074628055069285563323797869748207403722915958768
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked43 : HonakerBatch.checks 430 codes43 = true := by
  decide +kernel

def codes44 : List ℕ := [
19046400397250433527925397803947113924924327063815432419185230993499061375784041655850380298686999637375675426937367755476741634571078296867938463115382367098473352304180782610970889659377370904088160722028195206152321800517284637501364282163165168554349334272780306372339399189395779128312076508261588473253117914435066864673,
8780979382607364504985624226266278069018647420534283053706377243038633375838595375828609934123308040819682283669160002156715032777165782887579411030000715823644162246835248463243906796278091092755168783422396108758504184135685721864178066580797117906258716046038583135393063433943630321090531798524483239342945625233059397588448417808,
766603069705364849312970767224475730799402783659762018645955092157347533413224664849951456167641968600052524276325528240454073385234574719678590702178926694993321282440352526937515109791403846807264670945918428935725838666921085057502674501608099691519201059497255094263693928542665985865054531999491295755153696841987009100540540221378544,
307865109271286118262410619043471329899170516132751932392348754685844580499384130125938531452472268366024083874193707681149388815854299410092000651149439452147796671790982387580349516056420295601338481317353315148769802467895655787473347279849275824705420693550598298603137686780909777938609712843041316237345432458200178041466828480576,
81902121357379490233643214046330663912969453625658359096326595855386328310582090210319505222250425402528404207554775189740340190965166582549402964692846535822537223896167188057305245578829772765634925303089204770364977952990528146317908390465532745997848111071401170033031696387528486062377572161780839707738195530695449068659137340449,
24531681104664291503011311678230776590379524404625532081435265921919385008198234895142813973038780355896355650074028579263018418646552718172870805864297606133355841267334413846610791212537144275556134258248548386489609909148811092069999805624236581260644360778854440510725542523408011573230854534291634257296337646576870156250632176,
129805940963175528656882126358688950987935239343996020788271838048625979096101090123017865441103532411860839676298257887529763511404279251880901533473362509453343445671791813011537818130218077284631598682690378494310601773900287891337422778098536616669515443312131001431685040511891741348401946533089357167596076264013964634769045497438272,
2614383856580758133343619793746204151076142414687059482865817185315780057828405920052382868003586439128216878793781384831260741160968177635742279021345530571130946195008620507310594016934485886001062881441137470401172220716426106303686074764718556212928501613547499678932494232310608657684176112816171693162969123128940542168288293053473,
29623583453574821177835083073075391383111244882437344650570420316414604227527284971182367704417163759193315085933573307023952956136547424023494725770426233277064481540301670480385283329605994000591462081845648499631532752211297731635655557601710014280566985853385741982122823212644512670308708478652178624122252921546557724020720,
214029649805591389709103298980204292098760631175263942885321702366406383194255442505520474875048155192976648975240129683768447848210083975858939241218402266355705673668465672990276631280911392268287253854409297753808627830036368652043603646974988981134155869653687159873529380705982852321760638093503293905369684084134790058550305
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked44 : HonakerBatch.checks 440 codes44 = true := by
  decide +kernel

def codes45 : List ℕ := [
712516878802324438393631845003749975774007564952005212805211144315087259933399559090888623681264612765130084891828048965458646619657559429018727979267151975784804630718394002751957099330585830914409284131596286098846345905676382088911090445712975945169925707415552464490054791724417957021885528414544521807822968271410559054747664,
35221811163925727991842595869580678006960351782617002449344410605101494263312497332828485674027887357126182321701336635226474297591303750836883182754421592992145659557549255822361326092059012592847852898895371874673991760558873807008221840982831752259455577259958137321990327315248676984552395307442935869308378198119879719545914865430286320,
34275560957075839865680679141480477547033033413595994489017501729111589727903172320191238331326592791946494033377244407028263029767474783485472579377842770143940196970896241034028735987978553092069922508243873240696323743263233921139557357564579300892035087419300792295270489677638685270175856060330090012888807154595216510707404442774659998753,
207641663879622103440027361273464212864800056845014708046040558003082943800512964678390483080626834220305503284257572931512472300426361265816620805195490634965612901411680867405125536800414616605347945673270005395787540211075246823674499115363679180955399375982540850818244998265226405626482899144770991259344516488590458786338299680784,
58998963003931799842019052121316672855043183313720132583610826144658291081540748038608890783071799115318572490668150502685921770528915136698707992500846985918992000874774784042089806983395117985855061709873876711611876542045971373217964255748972722878739258439732969327753084193128284061017660795004129572944209170400413456020972490736,
3837722337291730676770648442751340760591080783132320517343577684367167513906393354466364273846927845327088430858098446779877518338042693892845727401792790514352442366092029386610646887905330101703458708820912613656028395544222073300997971323384994133445999915423516361324545203908739809804181320425398080372643219119390906111284265542611264396680660377664,
950624710788838699593758593254174896572740145898297429697663074277301448234844822669426028650936094409817486490361345632079792653259828304035633500823357295551241799522219177704420836795454509781476488035563364316779688810172857475481513996358771419374894074080807488826718627081186264812442522922783307099425245419467462237130699424321791009,
16230123217687042741061653181470555359254917223243187086935261019669370366620274266413038180796207234662335735668688203377206021611538120015247575096108668584986924103102190683859283483652514999295347068012123766467395737305793785987549408928359663922175474492509729682354915560401326182025050645972553464376254477667901399951939296284656,
2241852909005336663834100830777340935143937550614597110389922545751875502363106439994156428221746692540120389277597379529940741110390209922869741120676099886277148769562082376784370058239966878809787541743276542315379033303642442206950433796336687201179645423048013195345721093479488382391780488123814995270863907580795846942754748622733464286388288,
326257293464489320380412661101950945792585591190489145310512062942962051587604705912440560882724076304427145878877041467059485869427956228268395550737072183284556714149269107297305936074386128794057668922971559237926125082697564540105036663269332740861239748477415415969863633711859768321303721527028628722615932948011672520405085356227230195434401640244257
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked45 : HonakerBatch.checks 450 codes45 = true := by
  decide +kernel

def codes46 : List ℕ := [
10756556457206299549482231516794230914589872057362983775278235026027329090986491322672372131176904428322609006742466848862912138360783253198250599639445378156135706792288613584724350439858408354127775308336391601179882649174997904403343202198765634487730272777986922511177017659956851382984203009943034909429613751860649059571378831308282775908616490992,
1860467277563798383949354178184684864061233402800222777680654729898612759892973417998177693775494527577143450420043158601093922785157985638736398326107909187636339121674908621221931662716051718311596223926413251938861473733155050259801910232570868951306900841868582775004691446239547570621894990949383598321453018386940056501613514248256506140647799989281,
909495815661721857657939978852506949256784847869026791275851999910762179423583638904204935311119510710902713682096944585081292171688617590344580716353774186954803747800254619909178384342711890630435982390494517619588964974394468048743292121775060992693755489775615939214943976067214698194597841513474743041369168434955922245339616188267730960,
48715198910675066112541268228065856464993004574993692670642851727612628163231762262040640124427661688620193589131089726096143941803670276990217983457395602061449442977558441329318866968946900476025727663385747216545229302070283150923023598434730867788098385270514209665228754190939652343109215911404878572408720325567964581437012756839574046494704,
301369137354103853087412446429028666089190711689976988108941282589741206822207483941142994304064070374827328667323646888618712073439630480666233362319477419578952190126938929194337335028474762126069174934111556175484001683479128630610082906887796250323659510337644229292982229668633428447550363509471744190338116394267643611520161483984735116932537315828769,
2359305822360835090414723229426525087900405186060638473504187038377626541074844680783674919719742780107749983614371735723407558933788982555837983512688489056301521369890501372773636138355322051412761097071124771476331768291821855579453558371646885364848672091547557669753389429407053709515155550213276906844867253343548934405329824541827976370192,
12271157296955551669555862434379730751574909559676632740032006829387439716230523079668025028774934201992140228329894818645416694756862174300663920232347299215778911985036767893686802588847439857464903079840065927019757982179368598260155729422736565279502957582108462364588747027307149832666084213924078924206480266254179441806779898208964592,
5946368227294951305207130745740808523224603495518158172540026138380603809543248414367560667886873592184982220265971437442689998580327728994180150211297155953667132632882319630440583048670525637975527441947630699993698754515335254549222919559016239897327745192503353607789975105270012172966688764877061929615083388211112107721665750669091545920399960825920,
161992972588278424073135026790894765438194835935399661112124303823878315958112858142445774470612782200660268508041775345827942912579685527135151303090487939082365390278295954526499560455222202797597299016663891700975504076418885283159038168291416319655010419230958555396960639542874400769742500357055418407903384782650308836765050343579652546288196356432929,
188011323920747470307166369164470328713756751157705090329267524710246296929007876244499153266904348578100901159721239611481234962369216426282460856532133095518877972967484845526344312459926573353698824341921202740575416266354410368521139600362932868679082573426695936984556640423842283217345190533828889826181769144166233717336134303946956059168752
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked46 : HonakerBatch.checks 460 codes46 = true := by
  decide +kernel

def codes47 : List ℕ := [
364951584907952004477635798084683082360190855735842105338758878646565547879097899332189048040073570097052475946200773876150423395027591348526013291080315197688150554549766795467159120429528940319718465549804068637253991866336324072484710125971559544495395060763516836055722763819265839423986815043358232262789109337687575226639101367069614743596746866222030912,
38674873972632617623819773707524314469437983867788781416939630862474721196403603540774265214334751419019782775738138742564798756455123927708781026210140147673688710756058200884697564645675624723843018114928354418683444123199070507867346701289116825523471156835295342004059752555382674865713161105392383056449006186709009869950292842495845413429470241,
8042612489816338805586442750884522892700795424277601057332797473430204293977274281299086383467701253855795277320962874052087727430923288962720267910612221666471132155147953059500636648483707364329025783075956731422101666889668743275239506382386839615923003909146727708291825253703099736720951399616551657530292248158891616730774202800263019593955769129653751792,
2227339355324655805984958546639696381580230503981977114136533624901886156953085265432101779878207118371006300866180603872867981153906147296653447068031882561284245192717902437810042553418469672561799023624771340133150472950011766047479589688765252321232727807110433959023550783828409373783416941634488167288227558827118212914348314795981644829889034927023137,
1701567385220051120520387937279566637640514902545947757671486361105989832458120694332991850594629620122831545532783360306403393100218720336621774308191386274472699610973154670588377888431782492051857987188012002328708405692501602129077024574346746564649791985709201921717957398946233152973428395683538540291549503973250897670559007936633299994279787075600,
564504945359115332320957833288311645717671117421028977904734898119351682240792974801005621703746959301088826197862094929334778486747399457002028928666452577385654404431848128708548931045457508601864040846953103353548801445982418410736526184423285105204719715068069911937062484205587983296430052622113088235096320153935595232977767900481698526243654954838507114480,
234929555953269269615698728235825100678433737737856842295274711181436053785196820262879375875605956960608008086967103556559526947261281346690388581614898595051485432275340050590861431225596783992825616753774333626962355329581967743392381356420424103933045200389799345244065913699895050414867500779096117194865273048025277341494184788945288621691947115989994064389153,
28167456997529577221511575549295039238388017750159977034588503751717200645063899655765343681561997066886728104804623421668915529700812618937732839263969593015024347586328748950634589144501849229096144707464473722050411596640763655994184605586936342012242195892554127610234886332128842857942815934335206742724537797445922681607679310582500149106354581116944,
41000856736471028651141008805901536784855313719572152759644738514248706154729089116287321098730285324398220066697445357289527595538330841535791755867270597491136293924642181318115720103023851301013664681229612326820419678101980731347602165190701515095133367975858765316947428817366936092227548587640817978617847955489666952279654814454877925447100780528,
188440019303811119448124325048312226587167070145304390295610154646606376288226287521093224586352118813903321774535326547238090324259339677533634005375108293862049527504891837331338098356832017261564374685263872007088940795695917561795126504394789690847089477632422175722985908170853850859545587307983491352355136275825889850136231590549280130399124409933888
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked47 : HonakerBatch.checks 470 codes47 = true := by
  decide +kernel

def codes48 : List ℕ := [
24428140183730691446408917732032784806527341069068733327927387991859682112731073490054513064539142711186439713478575402732185113054887467014176075267804733289499164252724135692335834351325586063061255842936318610993579416465341221875208206145919779296968236225598034954796165955823963916997836771228091368318182983280428851561105890045528577378047762651460904626971681,
7548704783848022075334080397170824108327193712804972607575145467432800897819663927482593344928621001715382520745241393722013478980097004706697298087920966060017706027200223408237824548033832339082138979476774184367925374780942498068742789486925901658842531330264613646563053390197509614254080264111303104374776206728399640529798220034782410061291757792907248,
5365083985805069991936107688177762619488963358326665658648985622735289814470120433508300752686428871318184853942575894773243041259985511716714481611787398953419155434173895238152292819569755061086709105078711392910413939165376102615891814810563136560810604348137313882504282687459775119720257939504168026378827241457258460859013489413372556369413761129898048,
200453359126210405218696871440203596626079263822974877384856963055305354210272576899094791690603253220363411720726197551613892810242749703818104410214275058897758525474381370354423311270149110704378046137658157154349087675407017491020844297740550073746413395673635976359474520656956306367181709187388334213496054290214309566990838589372976881995922997797921,
531661320617043043664488665993686170305751230588043963947477780268730197889967528354262725912263885819470577768200189793016063382615831998190901945228963676684283753251175017820726140242336918216986344090121734075065010969279869926258862371510336596636842964461696385946178233756918534618947006476972562863275140947436800393266522207074573820781683546929527882993618928,
5826436332523402640180139773163652373301904364469480331345528611496897427238464371783870808107478362550115573955574523075646775180877573427313372478009695271115224479845921023776212673692505846754443737506759096175878564629389880512602649993758840647703132530113333575230461117380226350224760204614924569189646270699857367662271927126744147320685024803796624417,
2367440563666683874798924803679981855475158238735802676568418069382863973790625308760194468917814687250132840599657756835728147128980768666059746703113958302060433141319503817870221259152274104453968024919074015595239624430278648619005117916262982960840739258262079349261763995405109736307913794695249818412305438923676429762535503351095637771980014943247313901584,
127471252347733833079482595498925131293154085554707271053101433556161116919141624343882325862206184060367552838630088693143201220809193774731467801880095743118207623689921377827038821532995100715205149828103535770366166446292975975833519744705710329679424293987316501294600524020803261684788543854059974294184525709441500398970633059525994852060518203416654656095052234739696,
270044153847206775323921818104903374252008697676816066454723820677997067658998711216511490335354813760380126302803533605660432434298013939734538015282010811194064214697933824263222745325354531780547520693702961804143558782975953256830476882800472782544103851832338192691795780984112889123083789298792564934167669466641133698750637770236398631200478682265382563858162721,
900454372725555130277347201029423749111102111565370058948485444163882990959915360915846784295435098604774653921957626953015194943033447741468600505369049174464882111069852580491036362576962616660040945355680875579458961235012263613858746504625139228309473128019143921145525048203238953497469820253047416924468736022149715571961808849457976077308097751291214665744
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked48 : HonakerBatch.checks 480 codes48 = true := by
  decide +kernel

def codes49 : List ℕ := [
5915343371743339301136049009991633406245873803950929037449931688233032425755320874719982879106054404755029079297761608930401005593271831042365232942132951045681540547543566299834294145052298260589791471129074945776269421649466225052622064521673805633759689711740481518948396878284052409704653671140494311990674421975018273628627677149007580983147049424132097691632,
423371536326878443753067129330760165481282648330961944215705380149370440389196982658342706893785913969551935650682260406390893762008254182855063976001675997161293964602377277364674493843569083385949127733698888443636354750128283323248335509375251400869713342376078543046531183857823043986464869054647770918006098211232770892663559576077587883949147813359455428672,
53934607119708334633154511560379164630680886464345426226105465026547189671632424098128876643758583001860327323211977790439660876742862651192377375239091261790265077209250427179844605404089344168421156389330947725387752507437114488417818592647527670490113174430398464294513271570578381593250677781406050338418284585310463255990255269361282261565771245428132508886049,
22724240629734498118022856323376937618849091202156514580387687077010001879738698446576657989769724453072037896482329336062516246183482615721594992603339858218888431462020076499956951208796490942558710916201585195387519351048480083874229789363587742000907351005292253109243988438049098750384047322633451946086149190037863333441141640703490766168282828518993019699974128,
12553062434469199713880368472898600803013486721731460614420111624619508469922760532374860583108008810106544792107393017254739434274374333822428338330083241041607151375478237332566316921511786030950161506972852662811336644422787177664428955563116691778774137093567861035014549463941722837488348282116691783127701146976099227945702776112267206159734427116457218371550494121027821632,
50187946989340116129135457776877722864219009631326843391539614581994973800586395376840762602814131976007640960022426897660112390013010280209605083521935894451850006627626055641319811472269594277077285518967965742556790712062631453075933846971958705745309956789986350020393381988869425246106171860666812711328270224418909632199143075517682892932520338157004801542562276385,
6267399213056494040064849618991449714615643542038212289312035413968494378468544926737209993212582219103021576968906161704164437582005987630743356490398703387925731482365314302671280820990524492084661901417817996109739208417641749695979717019313034397127384189497712517914511957802053024331120607735617676192147353171733237424758054708808904344274617348106225633557729264,
230906871189388204383076565173477924306685545513439335523938974078332458084159839771802099121391545456705611446393762189441461901873582573608231178194723154024473523458978596679134212555193903099477277472674732900773782602709906165805842812780090903365285930517367500948969659543442062550185109156878290462608082148070260518739805936912870109869061369185620746770684036850721,
851260885099919249852799322284762297676900716782860872789136609856532106915438442205662801924151520431121290119130023920355306530312742159394816014072682908120856785348236809204819310569522709290055372607720285929544620728960310111217653678510113475556739318666958261202879139561375965734078376315453303071287139124129796798844795290362929465090366857069386114566952976,
1002470239344377543716352658661321179774899344871304559797277754022544609653888319300085047460608498328152341865519035234173788157480978022552244178571889694986679408420276377549507639152741234966523560345884498473071150275624598491844122177690646928920897902151744654054798911917454754422079133349480141206028872284923177967501666995775656559441136408536950198601518078361587696
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked49 : HonakerBatch.checks 490 codes49 = true := by
  decide +kernel

def codes50 : List ℕ := [
97918952787116745605112536944963878481824351432829698774382245091648737643882356564694906154962954976647802954801336358624396489810965494205945424259355008223864939705972114595908866825541229990310596280900164410869268497761585136708441511852892996692232113943249236066925892645089617955736445976145382946291276329153809730268112793058930067719728800693557919155385658069034017,
95571732353439401865588259937267952417125111918938805169514765614389876844546660758259494254450165230986272961003462364960229818288365249315365702215664370265075035723550695077204005364794102218182123132253775820521433691379734191455631212720165227051771000405425447267694555169348540589281023362233947401172332791182326801532345557021311552443872992566224619319332710201644162180159504,
12257070408493290931995004997940116982701716686826895299749740977181482381411685047866775781556702625162717847824581953001258345916841704732878618492964088333008257018767192141372208812286996906867118760677954320013421875558442044335286254687969806871911239602721991557246067652231580954810940298149166050428676918946244198824691664252336662482618951433780620578138703434600432,
95320321876694466991115740784552026758284179268488676034412598707829095139128371037084903070507212822687827778909792159609675286966714032918864544265225613671875934666353809024135270612584289724076972140950857070807610694466911825152270077745152622784470818550984992178599972739851081055929493699065774410695406454360820397941789867010354887266672165627271901813156258603660518341861440,
20522883700840016738393971415255245367194801849679209491829506801994058129523981722064125816028709351781915595150994489716331333060174282370221682360322693737660491948728225218511489520776539405080858696710758117272459301119228897950122708700991944584147521167536957446083652395305121020787599782034742056997643516009980466182543187679519763970617271080393539701109182089421857,
258749989766214040635733480267357040291747410612630710403211335848938947093741662588213073874449518838751928896437273022505933124916930561673497664190858076881184455961787103580357350343930089052669620992094650077500918090841192368687243543326051160558382074154115761299453913877838597229500571169870611524732320786209589440990501812196545948961108815238541032477024047845360,
28839589673900426633709294705902678400198194502098304271002032923902503102607073381346246336076615857044322380625903144632123437909442536119471402526590314497914553980513405144298466795541801253116300389167111795026766782709912076734006101589691547095611489961979551241431862994108876301485571494494897345496494213873642902772776592957269906030089889719227275986334773763912406628052885568,
31659430610515907750133721044176049648437267232777946465267976433127163351205546341172834391419924313717872127002775868898992915406555248411716247865026292647836182588822294244820627194257828961417305266628907523190883202221756869534329440671425048758611684918188664094594480777526327326939009464978177409640741614309769072480779324996693983398352019756731325738077639003889600961733665,
1065799133644024366621677603658647918932609656953936509000449684270415531491237825436142355954815450851107748796654251515350505289665544123287207449068753534414484413470834470152320842638443796451268644646065516057942140800766395052036263695501982191923514266623574381177852626392531016554364787812010864763741696284995801674692130435774460479071247571455280731030255402980364767216,
160560356144236050956266722646336784343051107979399985839942694085785184920633691554258671428557162562706410161087054486950734801114555513567954981129076828655356903047299751760407594147779108531177585899815696292694642375289175746042835729809125468180707470293103133799874448113880439845728116724724330235944458076250946759085544890333675236866684413064545645101379069116569976203644397233185
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked50 : HonakerBatch.checks 500 codes50 = true := by
  decide +kernel

def codes51 : List ℕ := [
104833708682109545328595162797599772583651517492858914680444303832168721709449605062691149902559654936387695493785555369959652057973404650663112145492882552391909183504319340468782855714246395135821993179327832188984247925668069656612476918925794918083476660198939097151066186122618939387417013225095865254772188796419232012960487056529961661616286458065567188254626763107069820136192972816,
6056264766869859035565796231033338705525089693090598342100678193815598481254189407127499098723037940515918031017679081491529890093882941638174535526985515809476091426530755917768979581357667040250869663272131366883725431942762544684483079489645150764516011856687706020062639078169087776181168089177498859340778379521345150192780288135105355452466068022243450235609309761520,
3010986962467759449085385641860079090260621575676012504880476478378962492414420062419013483555953245071556642024593274143899231798542207825406882734148765116625355953180625578739654978512212185990275100589573381982179559825048560778394908429661136462832931725938577355238262174655259698781710239974344212427696101202935862426960865711709905034137392942481611720260261864607257464066352161,
65324179158394788985574622796340530321498285008246893941724062325719360757724543142342982507587465726468955020702360092969837132186633663202522499651172020127411764329458182786003544745981249243956758098009551697035218359788953548193135747211209679424879949646941071095041744277938745763123182312986390676224364391857461881795053604587959960477842127666747369830006236527958032,
74048476775874891367040284023305563122662819132297421546959303433823962967598718113151723085303750938237091115189668729710820688136204735647056050974456518881364356320371849879163135238654847748325250980960391459997012966565296926469007000158332618289211473869506537226320167759981590350599487187978080758163652555659917008241635400676707761702323628477466115790366514486910636016,
2654889754336071972865344010144411705862087157664792451121367867749948392811945174879265004509397697049503766259488993212930463619887609952741837279441960181857939285556364860780311921166719399618632354939333852234484084898648542495374852963204480333281748595446406655899959236937180464199105106370108389863236297446714212045936661453349372294146999823030471218749825820750399250489408,
4047118013829516822262591177521208161554086433577341249485221058376838635784750755569264361942053865135909062502303871092928410951631152363899896188816096188415903932712191383128903134150183906421299348055658536355436680077236159714535603500842604443799568238699582802315286485350848494885197624985505053025996654731480588741790424420129024072665941192816518147277693085320996993849476119553057,
8895875381655489120179827019767530920779548065108262539542607272088596483312301529504384183670661193237826426398889084997897152252723966538553151921314403994049374355766437049214834306008211278308469567978207685462034416542130506946612249193822485578483864732642410221596645904009322907075665094220281636491159747289183830373751585829864827404017233659675335780932930590675445993456,
36893877573266912078665305024635317415408940254067182463720340691845467204656416485067676929184749065314921342517607157802696286091493206868053231387891556126551289529137164415848968815077589101195399408467734159930023803440301850595652357885011303657677569118688713524565263537194892489475388212731277935236827160578912529839232687177704812413740785793901018909281493282138121706214684492270526528,
164324889404216505367587634167213853675669774636531841107589620775603600127711172974167697358285968442874552294220486442543979380519231114502484001020815242774477509354605490355451743727291836668984289575301076790692976346116510837576299417088737067004365342859990748123622745840927023274569940626369891901170946094717551349070782492096491795516792346281952133385436150609839858410529
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked51 : HonakerBatch.checks 510 codes51 = true := by
  decide +kernel

def codes52 : List ℕ := [
959119497189253785329196495691777042958870219356786132879182732170500561015710918991105046144652271063058291156340059304022576912252451809162042836216369593739080590993267472979950570157947427999055446035319512186346420618405424772287284500594775308937678860538380130159019219993375444670850417963603958877932729494317432597545583980328947886709902051232328540189075666940075280975411653112745968,
18580472899979291290420190205827437661289892425884343342088660066610074425986189542823539098584860583685393659168252371891762067397806898767717663032496854997544688407262455593056816055225654521201904886809041869504416605455351866682089097565016841505942567905384996342974189352961302325440365883604686931060134106238354057415921181538589600171866539519806674053902395487654060953718630362344897717281,
1976950443402857647068707173983381304399275967668561378915487686553225588507907117923350599757559496013215618395700016999711236514438096860957260405453406259231448658559629808957692513845819409018829721600688952389401800276965803035720071764500135616762169161594851724412365893049550301887825180554596611205701534071536920603951578982102237370613773991603402074218820429305467275024400,
1417346730704527455810806904712449916414237456556571423246873145952693126093594730757222883134798280711167902974303791701094372714500046838934149158735276159932402731650768123162945584087745051505114003422104280701660948575960516200782759290069974724707707860201403316758856715646420926529880353337109455285828645115599143237163131291208840797851425148136133689390380022784472307498018996735984,
239726092670121844166670102240305783042208072049116282458602096710399267139276855972946224092472577608490045724317974569790204677102153980007266594174040027220405982018058710192618886796480368794064951870101081316572776888018675460349367117495997232723809031555958161314366638428336573581115642344036189718057797737540514437583708462646630768418387213500061968869389156514436662634910957864618150667297,
371268743158266693895443529430375012571607119287577749762252543847485045111006173831833973429279113786387493308144090192187066941409751859907862820539395646643767796874542425872226901155545747184078664623824139604075710274004817833892176737911183971587816522321452473272491642677590673931509696975600158012612619606344475386617384381897461000409546439971322071756204630932767597290349107216,
172693913706109979379988883036156374161856050970295484547154436249650990562219057233416251244523792027202243439739217215164021203387609322769113015622447637340934278297387985017292092621750218081536098571101608258030481188275933835250810664040921158405319075412798075546873189702345397861543958014066088601039396431236378566758313821567162530753333189259141838014329948545976769880364404720,
2072631780044941706852052252004923796154576134746999659879322078250695011826773076647880618861058048316133167064658764764578482334841818541723494479584241283249908507860180344488790519328925060577628353178072443209946133178403237320845294988458933247238083635225768359472999719292973619013266179770946377344224982173446687410996191159806915258346940975296744087734656285918346520135473919811648,
32193557062047665801551631535726534846609537622752446497474762771577107831622824990822150540094890962335437871249577318139110321279512575539522740912769224658757921059261125778037853298240296489594982044853172368383104717762355882412265553618927601400631122867027027120798680205502709410836219485965078850680568955680516192288452181177690001220962839262833468260573830457985577981925357198770354348123169,
62228454624489087986331864965133476925705949725846813498320439029759976383209065476751924536926273259698222473710967799830294173802467365737933746878978690313466246164136201247466020175403683125622136374014410896345363763130272563889290465459497327701088399164268705862254208469611010680058156117899283282665585073888125747532987745264477219133869644488584679554383633685306028889082193313393186513604592
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked52 : HonakerBatch.checks 520 codes52 = true := by
  decide +kernel

def codes53 : List ℕ := [
9408458448828162552780400031696567305268556775471990808760746038432658379127770573037082110400197558705622628522937288111949245535933606557310472194614215848303041481357455158199762638976605481772826556864882288203348011983119277583123136989699770413313915762611935564897996394624011199230140087034913736091543878968548450037967014714557324587848256574254137561985183738833802104282011871600704,
8043343704342585601627375341849626942767192249928530812447023681629711714954003777558529159058665016977675691080589562651127174577360667882502240919790508517014804875021917434861688055741617761791672023747058807997071030189954462292581200917924907269955334068493637620990872023478596169158458846053073631401621003694148019636017658503846053394297553250891196428698295429591731427840824996554273225830081520673,
2696507851875115735731672699015347992689111738722516797757914695543894927097060613238605652252007487012039895949605734550900774846732200641017960039761093370122127225041825084362514820400113669871112199059549544191200906827352473493701126542021660953215362497213429765910535952665509002713190904824546224040611440081440562485673992157908417240399666772890477945128981158874777966887369514253772902384,
185836830042307965361321905191943175197419725653763112809394518617295720944720045324822367229177077768659073483957435603013638147691642219051096793387084914248683825940164816367104278154306873113146905421269045998875612117618234197568201814630189394311780572272184172089370971527610450810798408968830069976277080940025867065409904396410768728369497540362894437492741758249622866895021641757190333473,
116095264398323315713865068921502103470774530608057906380158111670585758281894076744480168525238530084636524634729501555010553999729751090467541080371841730795803994223600238595567982992455144578743646911588155844676447381211580360306814782973565263332348307129674021653980261851100021407680349046384093412219981154051170008580895663356273038201805731967361664548620101130234547351890269161193226606608,
71494400151944251042277613854731108476690496595422010823845566268111586395913212657566958044209522470624208890255774091375694056942463521224139186416975670926295778109822110876567431150530329741122434344011625936888765050496214341942810219664192469074055830874019836795916837235274008458174240390064324833106046101891675987620755890287172105718045983663741586883387983980646337070919749006655291903984,
27112373065894209659935248710019901384156527884543345047731094817536765188106325758267577633809975405441274477027741389149753195268386962096540351385363384783301522133255741047219401473509019293501107287517350593787072134090652539974838136640529961919086303568485702217523978107425212420791483372418891229350980266816609954154389305147939364135542717127309507903456700704680113667067410487780385,
12742656192675862682732354692901715622978825505418758538827896416779398487269989701586769432053754780634458866214554854768196347622934384843082932536791817830599769435991158157898699673107242712386409372039702858887221613470371793256000314525502818735792481070315274162619229950447379970773082029479632040542896393300030845840733560335475235607276223242545066505163736865395733850340776116525372469158044735504,
3927398059304775622950947509679829304272156514798287220007451895729643976489496756911495979652935664913194691040545978655215937881572231305524663179500905572951759470436293013715085735263840210632066881889459261215813740358444307574486051348469950382202281729002319341237338685942831128128297655664146269957384086660601625180453988378078785138754393794842880818804901641800487863686856494308995886432112624,
788866971211162666184585271418329297926858030429917947014863001460992462623818156907849550487945947294416623812635738573387256722680244723659424655430940768678081413559647347162736785555084369918650923370612730266629132140671894753556466497780752917157887799540699905262874152130808011023304728005898244011053939446481507479305110836710739139157028192635850044317442330537216396219397715910720
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked53 : HonakerBatch.checks 530 codes53 = true := by
  decide +kernel

def codes54 : List ℕ := [
593241564500713093714570311791941336673284830314989768311006510820857767108596518887574207702321026977490151112570982344935959777208606749109071185888209554822757645008385631968783973448997423328946408045534622755822558890535452432196162298289937572104409641295774321733892580630805150457217951353711167000333485204892766293761341015326602892107013026769907951461042738671601219208585091967983428627713499358241,
1436467563214410987576917781961675802074131704153758490180230563574489515674552219357684570669771946643301781303188862878327871835796668957804959461022471748129437724540688902973938443342830932120879834164532472268731225381832441339808888852069150305239263050938183016777345688648849497747989986464958738797410376524635756940926960150240275993511790501333632771273051173824770015707188786220829362676027376,
16492962977035186006479628312724623356626358631618176834726801294023194436566731463412305846454715726928256332687225245875152821251653432150420320368234515097277115882427169830993515994324510280303168897181299686635338288363254340921591392200156239035041467721361420929653992927693826701076647031968899338447647169879004306895520488539706018539622851128055704472269893998849877012935286473136350101222580288,
2862042765916905306616990385377212762938908390259039097504628076998353309551081289292667646345816324502717647383808255544404359930381900749833396589600848795251780121582750710904111756061432481022899612411715849266894574735797062216689943412972838010896761058082208306804763833575428902791396409187304881154476132180955693483165724713032813157777987688367170908612005076562731294943384074433765607411628136424563745,
3708231703256865185474342617250004627599422873570958289251141131475272278005739076773017047674500013437780095440296589745106155884101451169374867758914963434469347459038741723302165254356600472730810202974031618708737705485913223178345197385964171068895195299852889941518972541620775681199117186384707644730047954130526776982163159815237977904423610497055296008356547144624627320215478592095872724153389040,
71604581402226692355627527280989115169235231448659763258473387656901149529561529200055372102902263419932442581888784326442359524692560421525752273768220711956678526360908491860913311773769691962254439758205608008761380078628408584490077254381953067631086881294870971898237846767027515812495599401673466460249608637352936612854367006111777682863538737199660372630910140041150299564922485507516877504793357234066236449,
10801993016385787190155612355846599149151406036146252410307154776661746872783916826836354903007139330835474041890946316001133819741613682421455651700239423392726462529825328521688569632386748424358130909740132154844902511237981827264034978401203846285516290706054045034624423926544144837666990465349050456552357085207814291030173502989680584507686288626804062676458004361133852320124508127911415556428517125101584,
21406372595505998491745991035422704327105021485251261377289683252747381927158438999748093560093249284126774891141909187926305103878327898293194119570629215601497315717154698906149894510429106402001932751954761641756694769687015029885622419008526139736940768554216878662856504601121760580898722496852058223537165030724981462647831920391525454740574753584484055203106776964798354217458253291005359935472,
29167894292940923641694902214920493791449710049042433820930366955854280664577957538333099757175061813388132901065908911764759489845121547343804695044057988284803161377290951687326620637122870299705804595283230768738521814163097242927466661852707614722190459777671756929516440761891587412038806186700877273049986749341743905615966697783125801938575833299092669421079276079980260022957941111351944202084102132802593,
2152433270697355233622847503077407277359227764846094675191725086620636636899650114565849574056970449295799705997876999665735317683154926847420227715712374559062785140695797099041732542853397715511382206179113480201934040167021674498923961758730926563017711700230497656153988697817044497671227495001691117332192959178318095426203230792042356915573527586679926816870403187999050297396881182999796690985485834256
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked54 : HonakerBatch.checks 540 codes54 = true := by
  decide +kernel

def codes55 : List ℕ := [
1356894187651393614028727178185969682729294423654844990336644912753900858538268907494912007387452091521188728247252241230089791449952385600056739236466997809122650186455573950176116763357288102211045859287744177316995701034946993445246120506122899987485167359383623645548817642791936579147083749862621219850420290224035843444482272279542331184025470182278301315360092491415144411636397222470567510864691507220464,
2387431113258651842695160867586399816315959213573783155213400035914185758171793165062036411155519915030469615082781602660590666809329287319975413982264565482501938508225799351996590037928694913728290964184161151195418742259008997546265556683727161590769983323155281624560988789512281228282720773601994693248790868593746447892395797807266471546911131953512589567178288037236676878193261387371023075224063842383945792,
13391148577514980465960961654173189445011463011248162777675369630182806433033841171507452912399030163988326221530670892682992454451783850791045165576816959554720144579269035645182446947833185637914586258868085435995991187984755887903094800337694754299424591939437792330533938495927937691548556784926565507106458482480333305704531030042023455743876376784807945751800395485750983110553171037398000374401080138295944411112481,
63505461298493962186712513478478920057206412539261498511669241032962797296594930178845011395208806208688171471755036656706077540268408873400260602211642602575959430263743578882965291655643696438582425550574560553358011506921121200859785107484945626783777637138443177766479398985366078385721126746599912265801150753795171798414524991329266257032019791291030056772513586507585976686327397438516129577416291223850992,
5818459805049805056941846170773375713624154529676710406726808534456562167367255560919181677620491964484759636582838792773617970539117541060969304001959570546577644109308870064347919723878910305223355591054480415536985949075758184091238896227275933864454152582553140420104541739543640356755719591343987167185604629221819509381515033685109538957704385119457124183005247352969443516996217572620408134760906562647654850486336,
3644069515710566184696400503577783993792227113571757370418683706069012741594927483538971992909906468556326516416908128255838624289175765629133738319699043315730018670656661022990998751037861321313747070970688199384219204875997752037632507260322438645247127174981375860532449752935525599036268012358210765316908940597751579396044768663809004679642329705987347059648382991783962117314416397038216919375932123276321,
151817384219557443468730395742700783079709628294440612885186503631666134530858480891537343021791840059355901934604998318639401004217255653557671453228348730211902175400898777329583990442760321377995468440696261681706325326503309999580173865916928063200824355466195334711302902402544046533620083397273666942464341591747898503318707548461637852310674042765053115606444711731481261679016165202711503901278312186889836004626416,
170836691500311780805629620595852625888989317312475982528386489911737058523932798243026399303310172197760578026744187387209390854585921293952512764467500745405216316014398350459672633243933175581558401608489453092462623085141525691005013108638999077185437381948869013288989642166252013482119312134593937610618347445552420023185592882874470936749903842390744517261388007689561055237676178306274436278328358823392930595890934363134698529,
371155792861947811292786442083128299926229903327703040535390956297740395161954541115704418073955056278379639903740992735991616315491677148583303738152684960970450814597309201763034149926261881363213516915950686867430898120800519384059630487133379061291694820763231261285216013146335170471875816403199207300527199872163843029741588236662213262550819040812952121826918913650300361254577168453616253714632237655470007451097104,
78281656031842665580804624692050264557740150798299396694091115108013815014997473496336933850120185107989852882440283821442222181803964580989024014151524867312347873451478043137059302901496262189008168890222679612811139954161759365912917666460080419253261190624626072410758547947502857522163823166438949603242169158590392357168731381517742284120716534252806204775094894901643234386922064628549378188967836441121819447280
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked55 : HonakerBatch.checks 550 codes55 = true := by
  decide +kernel

def codes56 : List ℕ := [
397454006320467107950438963029867339015670697367599069303732012685653411260134372016807758419918330440277698824123519086395297672003728042113067354459242167730472103948989776820215874325088618008148130112271981942065393236020215672187900554827645393814796667862452872774006738252906246628141611823293511991313079380997469593195692211392290585846402841709774733083980577240624407366699663097165666474014700586715534402593,
650101321892140805515995280698243873576949327220543311814864718144663526355189648491449410506004419490513817014667674638344780098656457621716474924102311428913056756159665134597278523067127609302414303046447044579036036368602794276402921940255039137271226393257767303566790560531284585824717373391084990685990581622281985596368073824261732306779696023350302282855747892485166219108369681571269501518964803725449499506914697100105744,
4514202268891622676384989208808355260890139190700411200266307820904754253573823495563266478176912658243383539262362283249156424683934298387086901191466477693917851636632376920991152112630103422543210756361075409723345554403655477300574184355436924878816536079264346658568187549149329611083164380916805953956697908545023141809763432882666510070168049242696434846412362918126816348494977254094643148397407621104,
372409024198244900685150858713526105035226833645296608185385335686251864389291689953051323578967102521178252967980559530821399975718482189514216297666587478181724146392430885905569418718209444837877320646259725649334921704593887975010890240233081352244894312469194663179702212132387699295898432661997478792220427684991813399774556800390174985853896085026875012669498527153093736429317119292372299316371036544433209245618697901826498624,
3684327190929011062187537392790210711150258099234166001511110470085403448080580620914108178406426095492614695938738974209782311334782214048750071132093724451205673553887496843199527783463577049915660342850969589113607131792498310292877515673021169444965845335294134709619986707531607778656645557126400661263371191466146661513622762789912775319270204166265576822417145444690625304491638398735717449877450697641809759274956514337,
15790051327828093829594822543864228432410364275953400189320438094997985525063812461300184570103702953110965745454073124053310694907783529009384624966761320073692667899040048549720783376197209484977191682362423255949653445253609900901341039403539805428573312318890245437648945896745752813329663007054703419322678090624557331822374981249631904038616946723457010034990839582560887905769448138264244780737551417511821054709846000,
5571006363003160504939928442428411724395009852418586322791376755700123916536658838996702556926953051908988967456310358725955544065708306369566548546216411106759350376322980223863807627434275830095051311342704343487813342777253969329091304604533816584206062538564178442061649231933577469507326406868743859464723095507145783446461583389747934686095049524067519463498215737316228480094501916015876338644301465693820296345207562304,
2168264821938561398420572457515814516013046866076591886923120137270976850926742366614827828243320326678227906606599521377363451737551541933533893159045356727128437164589453302728424959006382162355565611166314987385407425295652599223127114645800556285765358531356561009306655105962021509767199283514967333259552111372784499526422485468974382044587750386420133738639026940271790709154403849176232961903732313132748606981633745302765724705,
144316418550236235933086886339626406810440342568801768310886395326743033769084737814040268798576746801317455312881801537052313871758253775735973909528848745766310893537098058175386627766604177020784673449199910241303815045714305311158663800255190030145224173215788131831370780529637755640431099424931618396274569784264807283838403106603302635555743631920092373830349691501188957558051800366983778507203415501066038336814765297648,
8042576284969881050347405839455609549556547019803316348705101847062404832892433715820340103017822987128864003368402981423351338239444869742618896049767027393701233646238629332249008226392682697935121508986677254345554444224368637068576014237551521077941896884893571275361576240123254976828003748560354636571362266483025534777519031339652706606517287671627753306876551421640062853615752503590309440082976405138068669791528632263713
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked56 : HonakerBatch.checks 560 codes56 = true := by
  decide +kernel

def codes57 : List ℕ := [
60168859889711533137243263601869324402693441639226083732369920355144766086886978501016340716879385503608866551926330274704236173490496272695221671043598117490499246215703125359509860814075805461550129261260702613122880409944505465750103664225764163562476676534634185656546125882669368545931327756090910673787336764428787956234613200751294661303838245083320618400438220672996151802356924459789172853622847858374163369976308764219408,
1588594695113467263009420518178409619692191971825623895364066478360397622708900917711333801827805113918445098995925246728160067656265159237342171359691971165537153435709875086034922480491712599064856293242857677727105363628246018925244719149991142094901668514685431156641223765299712117975918651390564542422383299989995268765292207599895447547760460158529017928089906504748589599631171800657405420249345986268524746238202966167536,
3073892953562824637354757249073379957278876789255663734225536705144901725595466492583385843881293433353230123162741837012138169414575608665143057795290928675419456037823668551401444053423645194872920537747156341316627432452533448508178740607155923568244539722900727015538681821483985007185215433200173591362457811647866169759107835267032577058902854325618780420502717618494963819352570866472894739254736080031394073253798666849788700234039181780001,
209734241970153503567836684133922752751910684629638564929043666375392614872890135422591654806967446367487514404271073253742172400805837912547522100544690413079316922748537436704089113421477205096935884080246943347731508840730407563778179549705068659304530690217807722116257454612136493236308411586895301195884319297492336101462554807712128194225469557424974175182803192936071264940451067753732798902801815801956300048796247771810440910864,
584198839963572647336498894890230935679607929912546741855411946449120979972388221030255294813742815573006184380700407725697643069427708544379485691597514319938273431892469446376106402717572895553011242889789353359349219547491203177051950473961422259677595302604321355257204226205900126330306957408795622251718438727110931712094173069509511833846178293370648457836718885850046965133740180118002898299643809453486218636821324091376,
1065728287975806202794745834573506918174473217953010733819623662142466409813325091055736839434148310539269948732927732660323193513372363148326732223776543682773182845351954348354960346775912558454355491761771770831031737540690970086046004306156368861119267045749870181984233373052208128995111188213062791691582224564221718022873701175273733946856080253086425059013680930398512389541312791747745309983747455106961255303795564608,
819938623121329437811309946821631152650054115806445788490488417897508053454560306950109236557509191010017502517448421276626263444538853824656161397565703021726628614336653993118876973737603090871863162794090544332569130551403766253768481839741340424362193630059095838556910905256107167925375941340961287740348391613647639811404864394414558153240087191519661253171126153250179950327595285974355796222921824483670482040596260972839068705,
1551416367802910489568333127436819241523199332135477841452168843855538004891418095006015263681427115202748871072024467652232453493223297831752039293476085672771173068369915737224343595693110539956146333346898775604295797746783571007586052857916141745714101633897900315575329604898434297597382006401814752204336869301630076546392698917264159007991506716204236934505163179642532068981883799059521145572043631227565031434827023240230768488504872944,
353833901331747812579989597470362268109401641767937368435043692900303076414576659152021646839222181915608316814132345888864018150282812960780791439893458841531786177843259329978476237454414036973533007884253527448519480783633907355261874562731501984199592140210907493623802707834705281345846971803023627877375492162110346283665844654292156487999974959862857019429506638367479428235045945719355787095664852473875774293831554031680,
12400823780384714165689422451338171547998935002054874876145822218441473031063101687134725778341225253630636800983270804116169158103770794115615695682505312396979803863895388625947687550199018057525034739293203153966287678571573653194153786908514457245002910399348974846251142187667008305922560540109180638081680945722561609841615543635353418322700457161728357925202015459526623257366654921871580279728765865121133633583840715866918425179743265
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked57 : HonakerBatch.checks 570 codes57 = true := by
  decide +kernel

def codes58 : List ℕ := [
2549686614967710387968064624803517039398523132020953754702642321058989439222254806102989765782942590067610653185512888382455350200763585543600254510497039472748366281968366110332475605995507632995761493530370910909679374842868656957498719564236774299529633773036802210153042932153257781633764361731119548687375834591178450505472490954320304066311478372340102120890276181181186284112539725223225263447735148941210280197019845457334256,
182693628762686085640633782910078751555366781720483561519686519506416375996030700327586570295096469710758062776698664909895088413718294769909258728089997458348386691584289713224229175472857138634600960152089662608415488334126903944776569207805978466051031534116411606791508368997104582200260048497549563739233650050458770339383511292258486217353108153729703741190804872117655912579179626530633783370538944600526267971108353212684510241,
8943690672353213599800583946811636661236594094527454067336995022977384685534087638293893288504816691507133478291190000500810154220734344610225457961591567628107922496184706404363697139208787640007620399274648547345218313611708844140773950724571136533680952154981242729732148705594200169438731690265456160435773560285660979312778961439628608569746336479553687284279465646437603164709685125784872101226779803164047646155466235774474256,
57466104761147375235492277534460352679096905582436654398765531611403457617808036370826367578028546312385961489624388566051378989587801407518130426858397374164167829200547075848207394251401831238737354739423351007717065250677674542095558665718153925211107038900374729420591971842882207876698676701351008477329485831673613373915153402817289283639153034542812772922478188480248738707111922510517345068718034025438491140821370625068513611760,
961079109334884134061847885339616296461356610830230516702794658707535444578488167179951158148296831051015084718223168241980613486968590404655254271606873934265890714505239543611116614066820529385862662912576432983960298427814362140832019878786833154551450684339423197889789429148519548647868182395219241628167853742534524622932801035628051903913081262210243104640377342993466643762153652906130044160223520073585420594003974157313057,
2341334211243782730471478843833226175963490731903043012126514981652650389657861214285437387119644420133198075617506937151177871479508556620212831856886010120494049046098974608706453741573601948714057763006115484193079914892544541949038314656887233473188053079638037725454675301448628979276830665869887549260280153899069701021905759140729677664813218342755363720115969073304397906982705639249853965414021450652417530731990959838435344,
38929381714937905221419675346534908250563992814626906745483043135198202676435829989524950251174448232921729377426640009811948449831772345430807956314653360859606863944835143674209571196085720469546337300162492988371779510820199034575227026486193733257778946974299000165080247647366701603977301217806827423566986915910808868236001830857399772072958445071396397946188926364608643302230485639598361471000964105318642139355308271177027568,
1095079155860111322706857195336833088861087904500874060199037469746717158000684590394666725386336898913158508960539040655330786078521350206642903925575757643217439507057414100174726708987152861799863303673572683925142935952545861889528820821746576780079103921461622461886638900571631513878198895597017355609939521322773403110846654230481055419979859452688822487955288947162670198049800853392460716788859630006195810452082954149470126659461184,
31618940080362908679571667001582080969702408921701234689707916718437385545108176831890640993757431451091665283580768013269082511135947675351464135854076110505831610110493313772448250533316442793752797077634698019991873904827545368664817627002268489704283138450926240518166484367114814563534761677495706471581069371012511487541440324225564711327945177909200853230475276585095676080275288378107902306256992444733123238226832712601558663580116001,
91901213496661649922264163143752084737196271487531560865020675235222171856601268603643464300485176710531133014184915053251315079995461054199991129739809404577911877038186618728453050643929879987197402245642027486141830800403594219414212636721236254163703762400071791011179911266595358084521589024675194328219105353671664202130933557423418769470171100971109477181261665918555007748840566865835589873467469467815543376754387039925679375806643439652848
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked58 : HonakerBatch.checks 580 codes58 = true := by
  decide +kernel

def codes59 : List ℕ := [
8871958076194109811746585727445050661667324442446600398868400337135536378722234372734855135672966547333809521626183785338321899273252917099210655986982220105228790631281976874967057236000133421032602676183397989709915902772406490014130285894505311991642530759818904464993798803244375423517688408173963794582348758993244258001349365176431285062156681699678194171556955391019779850674638447284327735595333779810103449977021689482163380288,
34293506405115715464339074318273394775661181680575277627768672247528203390512660098929173580329780977546814446619138773797104026430583091846537834853500407114665777095539062490710837819578896494390291942949557400997937712823125967073463695310111792865939379350037780213741430559913043060306139005257498974732455464298251444510335848364134374653956795406444405786695454234382024130189897386403621169542630731336830550738030572258974597980862047265,
164205717870806832176319801103432265756090920389292422127989739677445093047372717941288282326608719913391612783032293110913448713526275962861217078744968691231551308608786094577977066708050670194429684615094883899997469371419875074077433237646449006651374175242090059087780525473701544252635673430597362981319799268883422013054047724799835920517956521818045553482965066066469216687150744926693955233266137892667412544009015947594994312014310920176,
4449874023393765823644360421656189530406025161721028362031882697201680623143149610249726648943745362700673129763353974323303297158983042178697892863906703188116327025982542182494526881874890552235634679529298734792781112062305154182287728423688215449037538226374376948527740352257759296371395113097402574699659075666343225233972730939514827540280506702119194953739325993046053231905654070995581679488029427490961050581749872832690512381268672095790113,
383864391217837583519053129951502173061943822201583231009741181647551894694620405661482857284816010110982094872680834358945543559135805051182780618197798660308451111275455979128998008413529232169124612990291281556328980943993452773036505199924655201436995622708548145506981821402668653301686561704121021700461438384247840728061943176060590884715444927936095807555636644596213310493692282706953085541911594803235060545881379700856099795219368613904,
56322745184093593106394488871387757693545139670338280050590507976874261676649857235515535192179174805322979523519580530824817638359358384946279895049088790709600009024563184445433126587535328887186087843849101673366687998217641942318580888136217082654133541284366215111177012112772938281308575368615048959117618641392720213107937053153514106968569686280455143579728732885842492718006707199518535692199935530476898558527551135215954180891837714416,
1057616240503370091227566564705894318590926917696888428044728882047888846197483379845007659486400591181137552679274217352391512806042824992378042020221697008175388106164852781987619626458656253149218352529434184567958584034451396634033821843764245715931815524676518754671879647082944850328301835539682270813511168408994693870092870135745232154431708934565541033475043996109286102457656543412559974231649659633602269908256574074827604529206338593,
74495186250453489914906158944830248862305850498537469573199281423939007749172621977286403187620787341328654168205497025917935556274414103481114789341040723908721458883005859480809389743369026452750803384293203235680900320753750580568874916445026903543384501581327941864818524559707110994284947608138021703597444146233271566263069841284821107294347555459703160396885541825748054851550318793979248770910110257460585162552626180033516096950697878827525740664848,
2578010975283110935236466609881363870630783835683384186715825603249272030816900406158998329460396391010225253923117941828066049328180030132563782918559649989353251907788910413301160964751601810138760876597835642032663216635069621484381950731040322491922999893083029211942045482186852088623850216627316605558065329469637505356136655884895903742840528834372082839594454572756522307313229043004713942925384393389627438235694326334182784337674489840,
515056179024252646894125668932311788628195008596531614250894474202973276631151144364941546421452453736271137342738991867171453956205139598744728843993797050877806108918614555505510098098115373820320223180071729533951822545505454181311055585166513284671156517478979555208071396908586243233773409065425784199224812447857344954716558582477456983201612475762877285415566647068523647213961755996874470482493066934511235699718876451334000246417291088299703731347520
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked59 : HonakerBatch.checks 590 codes59 = true := by
  decide +kernel

def codes60 : List ℕ := [
1804011090867655457943353006422187677092400401265424188797907785368666466236231165542477049003936321734579439882253380342316235855285551742002393202377222077540791357601282534043589031378254488665833025371566827050720199593073678491334603068810890964656432374151276222204209892669880834860704142746178415909500621380489636731122187892901626405344928802083448544745959439595232362836473200170621580655052329849912147983527442855049702347875060429042875393057,
283822584638337860746495225494506395889109977168357786938827490074502942521414960491731421160306123968233872053810446095418752797757692427025785255848167852193658737883909198974531239566835172088385348130417601621633007062490889938240743539660272878818540005694486030046697066688841464068354171438425014569208499592129202865812991891505348710615764676389890612466924052394895904811405374743696569225399258047819177809749507534205932553933872043048149969464502428618736,
185854887068142448874244253045000321637456778946117552758886658833107283882837301902913172947199609116920931028090142872526014426999237592187403254559703230842807171000610670382216144406425425125345233403750957422110327353642045644567972787166683315199799492145637553514715421555724407027259914355832879684222597265265612097475125624504911489396548590732263970697817610107051847317825736771454381195678659076766019850975288107865289594629287466098752,
76365146364892028111701538188631823712706692746022024813505139984014479661647923208698459739707320910536988815896121157683823624456117490610686133259605432961646087519974316555399008270075390165841745792430412220274793387854471295691771630248097873997903273872682127769713391655868207609991382267785355212330832466761603347904968175966793872340234908737772004891301716326357178885450143275498604396148861792324096098402447888293826856014425861843346465,
1535863442677056578889720318938943754501024568521891336159298825357694692960331773200782568157587639388507091884928686714290880501310605308175849965612661627491736836177936127414032103503852547773675751817815738603413746827813578638054542612224928596483146506294343547871975049740090902886625337476112347053237859810834084606937591737945438577693357131313695104770739689926093012448495153195019702104914964545588024196593875206487852326173308604400,
65962714845974037661178711157609119088132472741666079895243341387262870975687782538482370658765739853856784709306256377214933865437539787654933177053816518289560116618100788082656328960603743386634659332959332948287043405914477884249079270665234659134814068708974082191468314182195297954156837705768866326054524322475909761886723919452431431591365135317575994131258377418654468619545734221269709458708865185450053413250840094611158886283453651175729119160696906785,
1148007553404303105643039950783902243627736156002746448213514411827977874356172974182075101645086194113721206989138522154881382844762403186166198425425047361084895126719514995169413682909271326565092186817714725055642483167422863499590070769609773713676395947209874133456669662667452217944370265966883034483195227473885353019430266133072510116144034191703182256378887006789179466403281734903865394525084801217899471907779708826873130033314495456380038216247404369936,
367606514425086619823952635695203968756357186681697040166419206133308729465445081406394890972035066207198428718936740097595283791462570988733242678685128274860506592646283373804945462473349319061958793811864888530682355818806574644007092558324147220536019405635947782080263159358924191164743446404873752978139732161593508044507003743122243892082670121906111320489333583610348677029509640069406214709959067382993220627208007260888233991259212053729264,
27925576154231811269985697692307674452843428089533282686436211220997187649288688269636324764118337076729181099614683975467535079294230462940056541730558874894106004451887557070491942680350102648349879614673379044239295961709693790599888734281166091670562562192996723979548391942932954267485996757405801544118482564304285541454116107880640613820277371153952561293945230348238726343668558620254485023497901167767669241432169317639664916321491387455498086232671462433,
6409727749738040734245409987097164106562067605180494279718198500455200500961979724691544019864393712951083273588087861487480392491045843268119632342997667963921033301314377744668021246511727483049283901907330468811669311110751141622773101248929090516244227716252350211170109384418076298533463299244618927675683485830136187984711885353848754388947262607101977945235047013627729462011924856819503233459369797650379335131221735358517290245733757434697744
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked60 : HonakerBatch.checks 600 codes60 = true := by
  decide +kernel

def codes61 : List ℕ := [
2209392755015291003364384212530974000568540593805525082872566546118273334712016745545133173448133987483359662173384266991716331806203898183556686167997670868809783362120698976968416944975612267445862334499231848659775001234847090887133086387970700767552385642931706237707960411394856999606986522787145122109974236808785493735206118373612528261500193298436453528591960129647733631830959662714783004853186075506045382566886951036235509971424272576401392,
129274231912231909821730363609362203616772732525128223262671513779597977769643807027443440850360667279459665159365790188600600097958542441069212414722440242409875348828460112217980276011858858504867614757616893451055914107119537783570674587607269817585835147221489178510854198928193698361873700280984067173912029183223515123491660068835124084722219293560148806104531845260508746760084791436096381776685850218151034169950954874047581029937049352235205682236350528,
8755426278442153339652428099883238286010379148818029971396411561611695012647813462781397788824748951000701715064118768411427161021227980712715927981978603957179057303850966288635737444059063195795895495814994562224496097050115823694909508479828913507361851769476704400705317088372460399221121574985881876355843594737558780870549984764742373090272217173783012065052782878495968946900457867772521004076038245908112922621506370860327501277443326455565111334560801,
672548058634873975455846908067751287923029625898715941290043131460412955492052785780335804409409644575698943337444275463405882897660932290984130419251209504689537118257502570190045398276380743017823295116539173386282723916439190623403303728766897409087315587146765401124207478619548426803097560159865899212940001338017545165517787163498894741762738925967506111227460424375864282348346696483239457318982552708606686045354479592177642646329846601338864,
4056659083194499877604813365521216140967866094712348373369854647201775727136491240302250694819152546200731036625707908864378203306581407952632644990618615591112311013982203340812598205598642833655393132807073359290184772770493195957441290285123750401499653786567705557575292558565696189772606315350560257999732666593469666940914682071256070835540372487125051849131040371345861109516556484737322330460728284773615522272402383741475553496328226112596277079326711872,
1728703169947096582485053344814197778581966220033969286313356815998282540773189613429791407684164102379144697429613039294359004932246775797482595962940104236245641365466873810752787152278189172948649937766988150805611970137091789944006606465574547825767998756890099076058058174184145115256622511354089889392565090170668958335379283738581193723768135430704292756040867530742800297810822623620836514177737162076790642534641125404392231466225813503479279949734945,
74341685397283507122672573549415340006523869069993076823391850587600779613292466787832375941458988917152508639235434798595705038210708965871586218776494547112384248545565552267612032307693633821780444660116091550266189535919359539383433855033539729404001775733255367107423849111057140480379763511717427242824003824266321575688092122242574351786263899304325366630161099077124612919271595562591334333147324443451308976917660429644093217122767470106501822379184112,
5502124976560575139672691785056354529256084944510903410152325893689010149167315948992722338733013640191684160535423430783023687994178179620078548565631729210877481859353026673765186119794901499893417987043100676653130832974136944600065137294660543650830572416654023565413966724282410359676003233488350542533389613291939177098475499942609209077149488582079552543008585935645904387323586573078103817867865610999717380446526327130778876492427463329214656187468789916705,
55484142360422165831716843356154264920623670116139445051676175497129314792960017239329846091415134238785128511846083512226616103872273644490922064395463955695346769694549329557320495462198572685233067257896938081586882375817104988726452865515146307996150703842411368471062833698901986362397665648364422866004779289665363243523496294526033979683097959355924873198125534748354600892659121208280192533789859428677443205268420891869829008546118193407017524347915877718032,
2571223721375215719171967367620371701206921943957920561752505950737389781036789994599002773704463578710171789790463436838725174540258375505302320284873229967234380451517782479203860460877945251932146357104008840814144896495996080603722823371475699537666138251253492226991298467956965629555695603628728835990553163118092947695740059727488381404080741593949864311721230959967282939086381306808268376497239160886390888952544452095388084504392966193571461695488555381411824
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked61 : HonakerBatch.checks 610 codes61 = true := by
  decide +kernel

def codes62 : List ℕ := [
834421398227495023513788508707753435305211036069781293396881448406955719306178566059336666695830857980951433876697249712659319715768580816753435257308096893861089742151273751715646537837265477450118565971154614433327423801631685896107139120458577859673213464134682984145251242482864651131841492320184570750732564017244785390698174293532275682524813910644724023050378917107702313467245429021567037770215578474181780246035864097139034775021669701313327854323278881825,
432618140798045377338428578462638378371501309148057390872842755121906639812083968412415990142194739600036137356857232368498390939595185074385238070334851733459993058063599846404585259098530045761512417681525317883649488650489927321484253943757890164058242658126977540279907512291638012854018339789445852843139115892258961463468340579276865201784019246219847078155001770828132019258583747193261815220737071213754187097809492552614811961827210829886052076068247568,
126335082965449860037064781125483569395987120213087938513041227460981264156341799371500442944972935108339193516570821921310366754011195051830724936498260882652578988215020558105780716701124164554041724102648923520519268929266412429011106207354478935227419715124132347453658704350402448083260228295718103539226502004963831458548950239932605854614592042248078628123917300427542946081118766780849519877743592343339489951766376250320673848514969943136357354714222864790331576304,
144956055384285005104365132929392207330067366085836958487164167622111931745226014168915791126211739057817251726611596444973271271915159533501102111525716158845522193046354154883900289397676919841856846077564146899507523833136882925498455725206876620958844609652797087153702152820185074436252850338271292440538318434865987650845486061553309374185093945745494721128915117168789909038867935261742777574932736384237799882458082177265877106262213539434121198811395762415067200,
239788934992986973134848579932844828159624190860785236415072169136800596704228816602051762197507035041283743589614934250000739433565266273253126125973762758626232350174461400184947712434725208293818068055296924899780615903011597664790703771963343044614887239689856496017919046326871791859587098026144715253436805205100092434416081353897143749465513296745617414245746964752972197277877951127001222377738460525182078176884721431177945744490019830073383904298590475024297124897,
378738440042923374558204592238308742701225412733483492628627652934136458571472371477985787302702528808307401421415669091755195474517483495115881645437265758237352623871655280846017305966282819338594628123357832881939042787218971099275765341896905108603903645347415480722209308103974001026657032184121130202435384476865116028720133188289143520175384527919525976630729120689716573513817414859427540506852830559680804573738127027149206952799731858874026531685292560368,
20519859016308155562217608607693973065138735202906010741098155206420996296752858093951236817054508918035085619308025853042472213428176620538451493018114001528143186729970227371197230093229275732996391950967583361463457669922037217585757042537561475420941727383580571087302283775126516935561171248450421818058744698403647508930126680123552424215387472384141051289383756838718211935422648190654444072741764223143443386228065159549142136242807012685126444013752595487776832,
143095539946779186888270964184500984387176045247878824601904828226462268286320322303772603612686654941591974839107599772324971022563246169187196418137286030732179927889143065153235384321330514290381885704337774248460153677961429809160043854740043890080372325204514045698067450380190995955420133228161788978069842147595264332249869181713869200661186930060893536628314556617091622211344459370354320782345633298240459262049716428401634324085840782939797505690265598996295070721364747297,
5178971428782344650072320924865966463668081778162889768113063028790672306932010185425349702610670671520322294798456739056797256056956673365296847335639386396769213799546807987848474012268192973440448054134886051760971364628563761289717438739694436874383258724908467122456984477237257069130238806485962372751347988984802682160518363197716918374149039770230968855244217585286167597286962405839398367442423496936719805787701183429710446106518804734662250818874285256331248,
48315223553086048034987201533796088208708679431384604685330839057728776550637045684295770285940671300798093813928367700759410174798893823796743841183003038018749833561879890511320429361755268286026353183214538175573802357944669099119689916047588952071753508628330908239270812942020093969521136840512511333624360151527239962903500645985426715368376900182672117061352404390067314866008658190075968697819462507592046270006539980979756440761916235916496664021755026265545551979553
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked62 : HonakerBatch.checks 620 codes62 = true := by
  decide +kernel

def codes63 : List ℕ := [
19952580339058244007712773591850190264096742862027036937640973327376994258619717308164943348401557598372381308339421914490547717270015596509419815594302903110537343420583573439251400241083139242902850144275108178195613523974831892052438580084807979300877577761800121099633418727132873676091947006480474380183314595027934176059670572002712165917150248240796295367556270682567482573205579021838087115424060529780870965193833230016333116865315500584629310889399156702717308963887120,
638887686646940671023482407991463067366928104812230113152187087295853959362778229458419430966368981520237862305172939685109555057711615178857401915551583539727984764323612622207077868122164213142600001474317632717649959299052664088843223832319424606825228406208310656409280818737659397137506915578165878395014931575806222642213101505938350551295352275855003618111129442106976486398075742435591966815517349789692060020240386696765015667241420499897203131096748016,
3173213897936726971843250329205671320130003868623609194392834271893219931051057539535500487510469905078388111352473703702924708797528564342290987220061003373496020705852034045838367797083178465146552558956350186248546919413614957868975354242582812585936300425875520975376139940472575865387269411820375188076994695546782476390059277918124189177131802660974701914164904535709394485672357412497320013767204361142080400641025761247987163076259055455728295261061385289224657163915597259809,
1085067121663728464352361524988144317768526899085428021023929801861276651955751840259776550821530379327653507612712607740298591872612479757570850531192641533505308463348712171935728206880168378520764758826970441834295624716692911434378344660973631560238297710761390720993620804728023487340456969023377549515883016248319228849275662917085393933750881647489774891963877782795927663263419338669782269500471510927166705681167944037137770595212878583553001762639508621913893809475664451600,
4722038952239693906272042823696164697038695473872791780179745393867884247264534939287603875365818270584944948321841970977131816333264663496959727333404746366620622952167312818073886150941775834852157360498624854291394612354798556458045770458774717952309436307492323136475303482909972490343933525537718970218463213208440630564219393606395353236579460182564011550370251384156493945812332881133158360244433016658062580621095697307747104493896950999943420526189267308169906516643824,
16098246143995039341407586474070849822358391320910924578165736977239767827916490619658386811433510484008364401264349723026207078021539334203473016355154415311563855512766638827009318660171055598242885686993131124196847303172678415532166253798896225590127094431667172362758946429595300188478075906260886028200990690360611567732758897217029067901489614405581452188753714263059088608651982731593648259816953280156318386583786887713876208944263170364436758523259868255060694029894803520,
100450952686917625429769103883116404775116894687997477289101813205415286562182504804044889102542035536415261972215311752372759958203508449704217483531793568552139196859296658446813195844781142196698021875206606385916395146559980307195620654756747970297424234162013289126226150867363212644269833465638977498984920915228024979828860842943595512464988674536073609131078845967738001015735704942674782990302554250131053209710272824557586492018901769943598272133923546601329762906136405025,
109846886889924210809378266999189264130640324259927230641493520809216681965415936749142607298847884766226256041621872536236418975269049072792881368934464199334877742781419804422983122794507829018564416318632487179554521189374867138554552543359779054042324664287338531045995064825121400077926188728055729288994539689101116273410001054176940171850791404619073137402814590070541637521257535553564040301176383962055768259588058959902964570471503474818330003953146657516714977028722672,
3176516519566745635587316528024696783290375281670446928575842378596885878824937659449846763286001390142924333190666431375222351205272802621601573091169189042209200060609825535961977944320342253581726918771094849433254809213146141149034326101490287030058822849475806049401112469940232072673724897308521237068022589061284415184696019981671444570400452424613657799761155788328173620068671088592629445989170527067605739191704291691526127360230534676468859923929822275938410560,
2275177715993253734294244589467397638331462823584548475515386726734610494749506653436043887908272910883520966746500848866549595665011631609401510317244976809546707144717853358719659920585313740322953931731343531547958730468778319040195593109897194668070985243351395216933589421064604039233309234502790142659434825697801988829190321968691128753246996158510383786381782306498638258929221091102535176288383122079617226257425943083767166831155439819140530266261822640607207442375713
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked63 : HonakerBatch.checks 630 codes63 = true := by
  decide +kernel

def codes64 : List ℕ := [
57410376325608660448876031704598419252314945324798177781324170046658617765324576461670194875098902488099799461685396300718418710178979724254749777893781312137601452220903375955501698741788326340151018584536171347365631767945872166009058053652544184158429450684281088453202983426829205223214663096666234349310346113632858438331053520848112012037278440012663824323016401130549558264355184953982898695370463422290164759808114592867882580498892555507467773231083698980464895184880,
9301803394922209786417004428540672715465778401677739088000857674114780528826735281457908025923065185146480676740248265487602336843154434322799433840670744403589334317219614657751292946896155561732744623087780895189937639612154522118080718529984897253996223224209015044619656094496361837277321139481133090100424242063142891509462936591637185062476288673380847256461786427319547665459690336440383727897736439948523941853154427461980211153571366536567435687606549806909127108398310125645227697185,
891073538567548937421714799188750461132029053067033477609254383399413619138604530992655182107428073452882370611276325540806644399827804846715458054665348567058545032109552630152033773503470974807475775264632468494402546209326225294615119184841981369963395138842902461941676779125330890475642153891503922671872982453253792227970486461349256226751422497059374232033940193473744784232648557444850467833596209249097323152668896270302759646046800804901935073091726889752636439706555901371859861477392,
7193698589395883157660237280739571298037682124180610130241574793400343037354388903916077009243281070570911916859835698877272301522419901999609993434996405306937120058675291078607540321835098105481353982579884694283190168726420563563288372105177674970996786451387600804515491488630341709149754735965759193256733304750642289564626811509135609324296472497958538523264467874786810388741776452114832912639001897477988170541164716079636160470146666953143655863249377774430164340720,
5092950307183447962412950858073536258096156471550982356491376074045434750945179692887088321356499905782084870231696424764345752391828027432124761913093378674420028403694696065704408392768245578408020446796205123751800167629218424841559864390469791042018029216557619750517965495474134183464080350788480489875225616930114892097068148021921654906521790304829372384948696395266864040598774609819020861459715560034903098825029815084408310132584233001425565298330576904252209201153283531809,
4353330914064280163997821355608871882263749412602164054904411217222760403477321937940927508257864118340951332982370209882240289626584266683078426287017725525896982356874177446773825230645075414827543838436767656185184077666266398137136602286872185824272113359652859227477633542212239916260644170930198593169680347975710413314108867633336731326220360708118835741018063378683525859002946282674864450113008008992706165931614074988641065796581385665717192091702106183051103503512915384336,
27351655832701810755471252682446767917873208301637628295032475990925482856440994391698110820391918334109800673933606107427038240450194151217298392402654907638871252505989604310153150361312477042139756539566293883041694657289647788359713273469842830226270295626297535519478970340778844659015659301239540076348997243960183080015508651132468281826016640603776726916698112780326034600284368029755901368513873238556236603468640768074790173246764016125769094528594388803355992892420826241520939028464,
282772405618306625633740270477311638369946280033489803233241429850052353473904754474741969743948249939862570752426748312046080034867168495367455553026277042105175502078026978368473054700297939132616308751318836431554964077911558858842972945466560678512436759107963177931485427587687703524557517672764479344253663282918893120024585015617617612006208834993814191889930367286088351925358534192854643419174192914654848308435845937873912343986875317475410978225613408726807639786995472894975926336,
67752824408727010337511544016428711337742418066544685011163303785283345062712876550365151335406969108635872740332116880899613586249373552070466679261031382090559020792178303065991455250263146098426963820485093207723660545513055518609487264848679689227997161357909973297328708348084341866324389970825800926463706693387287438268838151691578608669897990127280580941869203270221573797553295753087705944799882395962523776175870438354593241406514743716098756160938475495836350292029641309840417,
19502932087968104248411305610361532978589026556246455608736311481617099705911491744613103595943251685220001815221463449470303046345811909199102361291313850952824492562665233468369336561508879569112142667165814546937102979067481829978413140172087343174336752069463325602371308797543632899074769571368368887848773644310130615575018624446023335269101892701323086615495345980389292736728398125811180356712795697377097165078536294527811004509410795506344963664565771215345161155797086156585160688
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked64 : HonakerBatch.checks 640 codes64 = true := by
  decide +kernel

def codes65 : List ℕ := [
270792955993351802645876153522154436138208931981249477736262169630968832111889927076227021030570463548707338980617938712579538853359398821671501378801062404164993009544092012944668957764698995963001161566956653196202123540205262062279151314573006760430574976860716531574002103854682401644955131627326922316642409607956373688404476769000231541683720892217399958371877515374247083015596625607998115368580029744648220935067647141157198778689895132730335633131084615838439862538063610241088,
72313609503650604810208145664136060905066781701275969098337455622927932656777660675735875565414886881731672376089546851374791599334601148347256443455018819209595644040645222870660095298587096452542350884572670989160830376875523085303534202569343530854132261221740300324600576708701780894280226425654420603197298793308042274669035445556574599629077599508723309358807724314642233332756402666056959437308189487170956614631497536042581991620470826538524765071493100549409095024426341416552129569,
6559228305008295008115980807408651884027887763512371911304769332154225999365411383534586972446307820959069363314711628487578596653009743322797912055301457378447134851483432991380972068057513667414525874530512219082724449176380832259283347026010083514227272042077294777789950156729683507635868242005550383835219766815733918738875568048469423867887419793646299841820665295967084369453147164861477493684607608634426928057514762675003486305767566914959285148027169072701994614864269779782920556528,
566500269605515991020965586604760479552282477774805278606449746493898020037793652755029629050796739947843950882035916096227303106454119488259635031977335297061297064439277072470624262119995449331784013371098660744217945772085490746863929277200752348349570464094841560234658425721522553268499901722750236013902388125338783722738732664690125844476939396778748411450835763654759524678907879343526177614724550837887888993444957284853840269846815779941842429281377820797265523171301145460556769076257,
8853095610566635962186049405367455064788317685671803140063295997907443722617605935979443753782564113678206676845238438363308790049112152663570819798727028504652055215733010316239278299764997070825998367061858418115069373997317149783761356270208485446164196210648388169474058474654598309496519207575599139824796949733134744206244007516283022031945812997356566117691852660990940905517476368173537546782915443017714788670777868542205652451989839357536558434944338007303842821824868314586147690512,
28731616137637675878537945911387330399552189911983828433604202881224630987920565088173052653304195199929759869795364230322562238318760156903560352145786638537098522042778446179700930718764012877153122043254188253692488382717955419866456297594299530948038926379972756292129453743113055619434248103777825825899572263669989368358853150477687134568521767783766426322776578664793181185031256632626573152968041751896657803557655632613523929063266279112476834818186459688752423218641860490678256,
13927991948436178373231177487123162830423185909626434988736613425463188821513938925094866026449094676530742273022503143713827979064221850167585785523835204157990762078336962986950421149268181228966420385070795512445180551876543634167336603596441071747364496964105890351719184235659362755460282254906624679642393684348911659209484002945134750099393936083874768391784382491579199515761494566541408253088935252615619111358715810370509912455077521631652615846640424326000432073976133744938356275043808548299809,
113313667818078075729028979032543743856548059202417045795068698507458389200024121934699106430289687443061821422373433632262410356526655626369951569360351620658573106853913064302891610605586285959112301511193673459093935170365922031447424137601222558782465882706778159039551680052147770814618861134286118291241208482933244909437284720271453629510715867597651584941030900458629418999786542030106133036338621556168230213838009786555970184240079246203118003844591353565906727414059551377605752157870096,
7180769374686839456797306977912878881549114317383408413022305864605900511878567685384038366866596521995120877739079412089965282847103965722018058441140234523625227788883280366438789246251382131610768954854575437532873431548146760129237823518224203649879460137338213089021421152345550432931669641362273474734139629806336201262582394808523105776824632561102037496895099768390527454295558036522864344599681483232493084621569899063531543268370670285038822568686264496402029726035288647520240,
7233875416512493713830336114768246062597851706937984418058125280234876630661532195813151139333946046880679447121685285063202343478801179541463826126325494327414152921226581568406508861870503239815174716469675598828057901135579391736298453718107131630637400186833694990591961341757709279891313247373273385571795656705099664935843429082244558564139352418140223127475847532142272874100468473337312152381184939186931191339479975364935290545697856001524747538421114098449986350257215180503948793646538816
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked65 : HonakerBatch.checks 650 codes65 = true := by
  decide +kernel

def codes66 : List ℕ := [
1455470148123709752605715007979229238820928539328939810117231906477150859724740638220270090273353157248039921753000639297436225943095328399011984944228964685574441816328359688700826429732033820504765862496030154177469972761463976311600969010832129181220798540038976251095922905345465281972833522771174280339822724496036323643204178055540400909009714023079359023088895871190561586894968808819688197141040999584996236144763943129768673907713716172657734987834331844170185081012031445820449,
34610315312408297169322506584156097094016032953362907104760775799418242371075484407731983619945378857923390311597869200312676378282232170468474807283142882405952637993507765056180967990742274249561010958516193460216418376709371281374157739635875114558135448433816135276953663617577355262607158502412268902450337252817847178722120563733419998338407500854124711819242047514665309392783799312532894792990882485539954634343187228283059216367781160657439094975594970265184839577595452313584,
157495349228845226905140942340283174374842463650349797434567845702532691707590912022315254465865846518836719381514234298089509135125880181203251776519763473734209780942268504246546155058927602519860267372053730089691560858029856719067182646846629529015147013920760170099606693005045851378614406886178108237936403821856111862438551546454637854791141482666837939518102213954864952773138266494467893643776310590280331614750498887533071638829157436709601048223160801678608741304764041244560692529533149248,
45717199948432918933949054187498118995870424694199176540112591710834615203577064331264303915192277973800397277317432945415154422092064302449109347574121426010947112643730750042723016296515772437537601850204683459689725524257957373744972476988758372064304616925587208481965204662343133255068563304026616080011106002793398422943867016672750164853341830316398696348111842552450219946296507639534623520830148699864730141277170272172131512062030999919100995035745120020984356687933100753175457487912211342369,
509583485654188448084404724758882328427089048749374006611261181353859107941951653989417445124472913112671760437618021165901961217619476400002102059840606504022391152541234476082924202773671486170025090951514640126499987130377951628594029641159216737889676630804425948094943804110775326478030527084232017398710328032461670850422288122017289310392886643704253147465562768128500375667788129536396694868750592682300728763640929994161241245276985662893299128043821803691865550918155286850031600,
5345946798165865784847299973116798595127445408912633534826252739210719922851120509149009097990125167510345100245724964594293686994221639731756062622644982955285293521072778121326781808790746015889456582910098083376873412815535328045533365757042010096697380326347980160731736240893744253767489801338723189569376536134480140870228570222271669824769715894935622804674248115908670983923084951270466294104848179865296321367601910985320576660751950113346207631744934056260839129890296296749800128650778325147028778081395745,
49069139145250684094827412981564769560434700168360055954931452759179412722303006812970820169319326864191793914405562861154057239692555156008031253435366226129740917498356230693778116877414378212672305851600820442155716083562623171076724744307588721612726914281613914347620137283334508839431403804028870149488398201700022732515551754604672727088063204506327839823684844322035717894290655536969677721576025851993744259318763060323033257312177506509658143815038623580963301833329951888740308157650159245328,
170941350504014151295648926127676443382986185441836591767659128160904837793339953565703787990238115171827570259789261985654813982145203414712231455602608756337533094535584171344262363399409880180925543303818382174566041046653217513340766325681719765836356564305041431010216659610289869313519346723703809192499499331998349521515291076286104199900603487838264021104931058517343784511474362592487362929795704192447484533018501970084389635347501469607843944849482175238826772793058030344795812946917707760,
10445988840165411611923417392552189356754026829959144923765168090940843728508178751627274784285951500244243710676142283891535395686487531868013222701320347925106058056402117635499317030964387383538640352540908839210930163088760453485359271989106721049139642844948579545611881032874740884223104601078368088603860993794323881419330760264922012292442818533436017272030496470363217566677644680441624361502969143974892975115469459781343396469104175689499009938506749068214572468629557890299927961536041729542001371718689,
12841803524719345508542612513133962655293592372739427334824720794861258305642743484025263124339528846786126145935057322119890949027877884957264280325902629882142022655393968700983100327958524618679519322126991520866561727379352909628589367239878584124051752045639739992842054581811515227705381218214798832532757245283687021510199147310891563162664781744391247909007774402516082046722255598054760167863747545903862444739047470116118982237441640266938239038162068699429454131284071810559495899158544
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked66 : HonakerBatch.checks 660 codes66 = true := by
  decide +kernel

def codes67 : List ℕ := [
13264854842778079925255682673020990727225847069718360664694145241202295406014426262026597345656575608505515271547310291757230186726957583214398365201197899981085613507013115064159417574980905092013781070987344005583393948964955632865496943397055184123572543527810637274679517535808196670545379397215293562336703726937865418351457634829048330399323399810138511958376999784917849994010418689536740300113209556895297616736535568576681310877575674477914085457492621129740636490836860285514375217314453175390192,
44237717884594786113178046103295729516690063584680756921412642187141604748495149586611425220328496446983313356576992746437740629039881940617703481418684200877706470977761131345352469450641632021912464479927918691321042926029228737360309759828639556468226844671532582924884296507169825993787987005108748416485288852017586895067598965956982045242158149351629385165073064936380164984895674306507174882821286517425899851439023704942360281262314692038234608086355580189592348583882661449714423753868186345536,
370712516242575916881912839610600872295397159338119314006629671766921496037725844156242469797261494068452362670017675154754713325849877088612929522375726286065994153902658361581753960424656703163662418029351650470435124229606839933786676917896102893275323396114258940753176936659754872355586422726415736376250029990036545895367394259238701681244782492650576446649630071009647351163954986385524158074024203246460933752206336982580355042746314718656083980736751575197238421660907064633908965725377355304973394977,
135963702271458751991554996161719683936649667832193187349150143387915471930331470990459687508583422619811667444351670201926662259450614664647396846543706494359806226364723231982187861921684922779189426008545908339009136069358958646459246733322923772081232486334943491096011670314595110135059425253483685261953369237006410260058040841546899658498188866389806502406416886015773436216119466525873984603646867856197228736712748733383753455387287607944036955471702770670113899238525325138718426128913444675506160,
9451066395692153783868216428285196368289361236682179923303593895457670671930092008500741429720597590735480147307846351540137770660638215668229318867042385645388810704696922115208944743993752947431806515998291923747811088266549456747639153364896408063913848672218502906231032526734517301211397348974983486447697410305061342553433781401902998367835588158289529754275154711376854386159755391958871058207682173474417509856381763323862965891496157726296687617185155020260480888257876336087194675405619484115341008960,
26032994746601198658647369985800322229270965194113414156618497100531885199368428467619355664477528883187329890306498255778408410371521482770354837507862388289010650091846614453470687441868406587903877429025997415944734408889441000885177646031047201263569810508691311890360559348371292531513512010180843350689075003386425140166857656846903033883245491783406810772145369538277139151534511007534025397012719502862161069544656452089005955494768516248445655417170395719000792208018711620321335919476660528161,
4345634797794243734164873522244369190810994457060115350177115413785346050456878730239685127095435617130334897674370484944357432616644382608148596641357612577487011331754833893680351078083812866047799659902999705329779035564111405446084756048281705960805563254187603695037407227706426112244728771444786051483532187993337407933196510896529522525964929650189138181627750691149794486129984390442039062602120496656405925626554871839576218614735164810910547301637777798497395954278457002309404693491601392,
207941678685395738052376694111839241263784462979786199751680267439145601990858078743463143824297549384296637077427505371443268607525195206166826752253526147227013627096320630728370970326693333924442625526608387799488257821500685319839564866666726127889868221950718142988780971369950420477448029017906183494776225795376222779887442478352785366048002259550367719095610062895490078781807673746457939812004211343391257961911131331248613434563537367928186479487828184377816497465257933498231599781735505658365909047007364339803169,
89951660792697142442076798958396968927287142477298216114505446762836867554228934677837410319847070789922159742357013302908865475507075654865710164996805936084051689977093084938929176112219209785774222759974156578289500517760113267723164752640210993154690666780309116217479059638056533188983635956025663793143238448781381759286489468210908648472138045710942514782267416159609531563412148092271026517732707872770208956849177662579094871994446825389117718300120323067534278924008052471954092550091092666481612816,
5152819712435398727453192925511724899195575458769617789223870790755381728929578847555209352807027628849301904940707935237074468925579911540258774113474189368002771695951287816725859813585976739899687552177126112249670515016605660304493640006149618614746462481082221361431919862826862569981138002194752183311579549822444957428394453832612162790972372918030457430699912905992869533068617413255857442600881133711861000435264189072413613686891092173277087034541849642772631395946396941287064898839755345906942070768
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked67 : HonakerBatch.checks 670 codes67 = true := by
  decide +kernel

def codes68 : List ℕ := [
235707221774687532392845427805524057231450030956203619117382409867263286688438476808174125830010957807136017730682082684106422495884074265045296817516300856981614012031950458328071676933599942374537080084340019882476575663580038205879317261868676218836227025106001102473541179278110692525310718760854414621871998821772882184250065452213815028927693987256877387005698278428170993007581246652179579636326728004192610694539129124458131389871197057293882210121830646894317873357249807066025765639948896343438903324685063234593,
316315334628345030692218648393955462052509693478137561380789680389084644338479833008856304588413853107769479704642119421713232738941000492570367546720404208003206791432890818325292582855529702158393839122591255731800867440427169374549688306674469025337977482424418790477963403303618645115286290703832787213028382393479797504473126853695552261387625491430255790401281462959550047102972799722706588747040922944943986806964317006155426504064478687722580677348568614806630267817553300345647572047551411589276380403728,
26286475261389659048449954929738141289827261146806000458256064034316565159109134400156608933398100587321507699098220368690125807825509313167531159821103567800004883203339164869059764192846900179078195745981356619565161331984525385638232237676931657497726105170964664621609083130838895777397151256090377405059737367602443199025050915024349460738981897366681125422373143652499331171378146176359970181067859852069046419142971720853593529322335403692971583875073461067273403147584355973538799511093928434955440112,
2808996359558652253588518390305427774815019682142795312617693070794912878506350486779733119776352624427030540443371425812676126671408906513541282728406947260393956422030722853917473911589244757675053502336123418760051594673469261604602203612878928906341725454012692672004024421454715155767450210265604608171029243134992492495189354816882525820865364020135327026639741689641914651827911019019426760898815419850532123782284616706280332588914584403970754283663636506418724714841258280004514518497731795089520582945529920,
29958605417416973810060802578057071873131615836421528726055355857860676491363061574194869619908323228704867781221749940894092672896726535339891784007644472809893195736543190139521060020499473471924909916043824209018560013874416689291307986823167748291769981070114061373337024965462779963098153776815094495373190269310843467395852145749049865189296679284464283176236029360450113140129000412401045254002728103013735208242633675349567753476772436387821553352400524754498503753626389173020052190236008913819614063464834081,
116630056005645209749782191388965018151582064907220995280952362456900900213936289727493294515884755497358841697194492797336138245687721419005646969057490460637517425622460110183448484876207658743772050833035292884640191405183892906443730148093728914083806820640000210471148939562361819993302983674429819645634461547301977026763422612437677118289174987768432937377059374880404253347996131945980545360699148113066759085395158722177128354359230248243800752952247849895917395428128845178254727225149175403174746918872331662118896,
223983751678552409893901169362842966462348802635535626384042196496114806329153157460236224634140521806041946291883465725675295390061519755349535927097408356638803308878909530931407673881495617158091461474551774655433162315613381905470837691621121849497790226222392582746534399179054019220723587572006604671053024594196096725965118744444269395996915297845252380832426423170471880836291394096819422759329800162792966874094745511692698407335499079765430120173589461848069683915622464626351936329605357433504450517647171036437405760,
26786404532852125493253722998396465132156334716070934260279489055052823876953931395119947864316344806831331597721091543715942189069410915979143180249526988650106150490794173843406487250619897497961769258532175105170222833413029656806960438700584822270299508655041487972803648825773031756316275512599089849188635093791559106249966065736244831661923588581116582749355613394139193600934189594610101056421328590880604086602066023187831333363514423319626613788611691015477662459517883977460313421854936516340595869591248906236224545,
1005035487314724139831074310109325435542053171687795321054694524764934134268061233027246338325148017990605063107976048304892768188145713978235884924930670697799418764715782439828134994185479358237141221907951407941160932565469116151986681711212255120343359524248351286680836569739723646803622504534723372993519283016368588725929005104762674162560218913341495148988968847539501111834708699669018681954563622474371142071399540190130015825295157369447375983937255622743995998666749183456463297346977451807674710609904,
1397947033748893469483366077258948142972064070735267624279713699705514326117162647257967870932860152247026705485887316640255645991623916045402941534799326969459856352232640948025958677745709129690892270180416994981564180499716222868946697828539383949535249130343713012266092306008440177863897279490756304461070783139172531698790909801390783359535865902463353978036651007259638510319155076519955171167517784592874317464139102510301585917500530529786550603578613569308993819030247621238352268460936968159175068092272288801
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked68 : HonakerBatch.checks 680 codes68 = true := by
  decide +kernel

def codes69 : List ℕ := [
4763445519741549076151703197577113773807015840687057808105420890237481355168620955230985248061045340860797037918562661824209306898971117768637247599276424025077012707225099759397809885186122646992494359872825953719063233345440678070120775685671002536729125428018638362347666314646089626755874049953809279972745006406527426731694817424321297118276803094767760896083654456782669277969330810691907152426940925918922221382749291859534453281569708233979722024583256920708049136768018558723314272711857825365162338812072973801488,
158525852784921997468542159988235229864738485516494617641787698075178133130449222275374716473043708627057221126146294338331950528219613251211372725420351975602110794848999838042037730960487842611726717600139059278854834474410657272539136854637224282915009054966788703998929503841009407699308303707377142078970668677831616883185267957993059142829156640378942971135583097955490161347146380505689109649683982033398488524638807643952107234207687284133813878752926258490695940522569749642514342700462676938231807855427571696,
22318719630789914888534561451060213165030777039463422369183238257719887372058256630206469563076252151814712824566502997830013380566034177634290195176933027463868047124479999095072506079040033857576407576258091590649113297840556673614576227188320421053458697720345502124742912548341431117301814211061916451456334221032493552380935373184954385219614985007095659174399724803163884104073484735082877851366244284094218557446316011368483577061217717627914174237272518420231806832114868318282280966471576447402533683571991047111329999561761,
4129204936684891064966790676568278322567803329762769902077150197851826037979328740283531336604995288653069882477227965760819789682996188756997621160708638284155496250245224304348042348370575612464560933332729567801315732176251900157708781626054199210067092247146607158195302155353119154547012537135578317926609960492720916053450369965296787618847936237527258491357170771696396362906507123506556208257841309657250971753558105044593535687614453237519172923420280208065605671925178539470103144460352924107679963152,
289253486778843049637160316181816811543589392841375833260007137640463242047573304285830447910923052902492871731696723051338832754835213275821345206556848361803593380601537227434777584977259005602150575144316168576461740241084570128999553900853671398166389325940151430877026762515683788355955109139500356366106077888143991450840809927139803473334145645762851180502824366380630329673457114552102885209132122890738646274374409413188693188405079165750858878600259442847967214350423069846253615051353186787787126448684408156659372016,
1944176013480983338975459239239208722799056081629143915728996235086495400858014817105673246694309637895489471296434562866657177618546812454348548546105183645439047537736695846110351281910812139084664398471292460990369908656873792345489870947865581107882110456971599629658159136779547543399758198742574320076463892054258490859309265317557289993874078865048982247364615276061861261257236282965827093844325036614634758559219930551476511226056550336551800340527525447005113412253294937106675326586712555297854838178032543043232630620938304,
38770677932433305880375717359225658719147519441906060926150667774493970292467047102426139097794227644618156912364697786595090780331355509582271704287233100038459103241585775456445923775823141225043045766036627504389551251686824927768089286346491343115002357845322623985743739732228945176079212766619576584715292585260883694193854000854924347565369424469477006697029170535245880064637259425565280933139171879730710525843547450176658101875887447252554866854338504197623786539869741870043919979540266991270493077457169986658991367201,
302184510451089816649886934466885131581692480064683379245345768889546564570726942816848212969701419942409253906997489217742319509973895469537564423569401854207596661685370080384457432843165345250948793603022803892707527163481506421212559425096689764311851858272631398850774590066529021831930597950271824779980226281166749459048901808048111896168224612979437161078716262316873613785228027012368353566792510639927861888633193516405344798267025250116651651227590451046044405629288723944191838430783691383680573434900718032402763760,
6332111296438703265294667347007108194779161303226843237084231325395547503028238927855195096418448411427128076738326086268847461197923558843618105298442270641245544720693976652645673905537055921830498918268915751555880423757618089232922315826017174064633363161788446843435085013228692857424062705082166605626250692829395549937661892404756752014217103364412069205571305508450091978024065224721414244562559761129105003581476132404511460517456078864685236349569629759525130517878844959825446080404339110362208842540152292000311334409986112,
379781811203354680062029479698020359382503666566509495701514663484894264914949484554841567397157835865375187253406437706153501927376979753470962601079161053828313155116806553209767753164931582727482943419262221830728538556103307698042748263405539069464694411472327461570033134918919907467132811763571115525550548465151097885718030747290153066000546159570454005867298465815268695844995679340968771247791537959170987105434626755774658868561467240465451946336223892769775828726233072178498248518024164951216386240299564299453697385505
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked69 : HonakerBatch.checks 690 codes69 = true := by
  decide +kernel

def codes70 : List ℕ := [
296775722435039119452040615875347764537366799733586450551283689971844696397428665861970604555506320916162927142057921770176943316430547056307758941084464875908969963111283275659970904090731089379192892392643366253888962133411367288843444418736017639884283007725959113645023349628251668917640967100871692917179590485988669532439724422729973681027559179591639039835115328001529264826904316984873430627106074740100296131351686788247823372887728124346513493371563685900071553315621712149506301027286812677525538244863866808474154652651504,
151430231198817922465851549535287529113083808127244378231465810770465797077165573527586315449861011245145438559427458177478582701743141703439157679542112718228944332448429384597220499289719960019086376640599148522039432247009404292830661503536440344508060786224752070359115512346801937319901332758602394181001220532459926969867645565660136487134799230267910641807807299720031323928326138694804008747696445755245289606451837055057783574478011837679112607970560787573395154662601876354326703916927346669866290100572220762438009846233296487920770400461857,
91204011518985432533298407837761627433756498013809937363901524374748181284410688538499467358389014239346447975734301488611419375187244330938665432896451860636419526210284006267999675262278484487943914432294166576462063745831434549376576019991109800319316913926360750023376630438651515066466915403252013245624132015762329512977229581438198459527633261877416435590450841897859513577955577512467918040204254004844860562400016627488395504394624158570657055042108396877285062519113806031819496504660997504503538744050864297298898863495184,
3078877585665732211099489778130880762014000322197616073799940721907284492826767106078503573518828294151951632134027202057805158641183372381333107277214306861515670793195728334869219017708836286693039054336165851425238643284543652647224804802391674724469617967002490328500864445871604833169882944728418098993441043560645750508292367879490166691602115744078781276321442034870694029259295477721145081207744410871894124227389913542332828435461067184301718777267018725003103734681474176317751600049039924400013513619017441239638276558832,
17852168629453364308066827378310333687337425824105145163371922389492085444008486859838182827935009866867192288157697454834623048309931385750778439026008347508953603954392113430550543297618403204898820708662820036377350691563723087587610868972485937437847607158259114170282596241354370422242103176916555246603260699224755541377218672083760726541051192032141254724248816503824411301463505368455410691205320610356108389229556705249920205894075262183304645225957884079163658800655299658825569632547867097503663360570797663265,
16030085810963374721182029795776587924571503617489410946767406033184636884017207315645593323183782222136091224565425754657049530523662309680298323214976561291315903830191604355410821180882089909733428816336857669335939957057463053680760374723367167692946755202985938254797281626321514358063844508186523535298108958162623072373639373873805769976805309830956938198089264381655650313222961337188011718337115306521186160214692373852339776353745773946743976707608996782522090945998614609772674492720689776124088797305933633552,
32074972870837970033774388696032443807271193878357325496602948133187732055582008501163303376435966903536322004204388762872500658577221921275516214637516559632524108576104598194279947036112818605639370408365246816166768351491664267994865482472990086222540976030052307295976970006575520846635061201106242033037464343480826580893244986927911860300443376433780852582881509752826734906983874783044297472384399115756217853748307336921883775877178888018219015871405055020619432714081967992510787003423451895309297065565048786928,
1509492681366691365227271968995926016441067655429912645176866016582214207607916404201517922982879871237323253302936977128571767011278034149169231468191225840054685804863559336150223401491721436816442537823169482765047971904332266093414904953176977826049117300725787428357261036652986736674565880576306588662133885843835543684162796247466174276861269913674771814231350594065779040909517823107895859158836191741547725942409386404688444706761628012551064479834845547372185144427890175897374346136090216969890982009151838712435657175326784,
323080808232949755452916504996261892722204850957628098741867579554059037867652808240665501711583527666802620031613947179929914974235768689102382104697232270930019685042230647948236068519546202033994292389855429892586438973205065976677944498331034768003661000738109083849910220662980445303439969001288360382521207517456334096167218588821345233263802625156511361403707404349820180674415893827148006894056654942412786356161553969131791681916978709128898265410281448043079415810819162278442154216195047989459132285882717764716466221900833,
178679727261817887023515275151022321190076900550424500696899819297421939174857132587668014476760696035727750534234702052888188862537079211999395253778383854141196503647377785744671873722439469979579912037410009157460635469153512203407851451968091758896058197384538549175313565613143296171983989127251360529127619231706329608333782950531937231458797328722778436595480727381269436880737724129476769718498558469836971690639516651970084303651403767849820944370376960294558585939449977288515125047292629253926634761797414374274313671921648
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked70 : HonakerBatch.checks 700 codes70 = true := by
  decide +kernel

def codes71 : List ℕ := [
82513392686301720532884468727249349454470815789462780361463423710697405949277171452065388427221079911471973217813310579627414234436325020362009329546349004909609281513389276416903866135552531160008885183637927005676140821132879333043784280129292763328222445991610627315731966530807663279863077327488536241648916654286962931171921167260071546860217838416840512905873816290787824259936513063363387328513239818994909085311329084244154571914588056854936273088018604096587691732385421649668780954693002150773222247140181663168067903545408,
2942146572461598881518788642393379328505790824999708868423466725543499523348383572751561958702598990776010618501224196425265662030561771788740958795539989145381533217340797404633742858755378817159769021283614874257088248533978577158933146814052315246459171432134262621720712420283353141110833662863703610217749717745360345073062633944771527490941010366984989238729911420056641963891845100393466407592033932685984937364385683237285841163813500021757736013262793162987670528957525617658216355101559729821200990321299424311631639130947189196481569,
2881893454921488522917118064506454418146570932051659564132669358514243417736685727057627122974931196634245983173758828369159206213248195369606503186502269423046511651832871116545632847257277171085379827182651198225342498674158876494264859666385273363116156372611865077118234263847327076940191332552456676161031046476268275992622800641876166748749220536160328689183861110823267363577644606147138740328829596576296399571393541616018201819687422675856558102781648251937433402418431470446107007478413741957069474065943979656990704,
870060190142186002370666808986602271186243176759110900416286841931404700878900657809331331055682535868454384282567000519487491284039997686663532260389840889024797342580358316028805290378410355686012298974748568868570504067842412434105985345168248739806805622653624116797441426818214528420956340098683410971332667182341841006740229338582411886860321693774878244274657752723250504301835412008705735148371365756462595268381570775135640831724681412124314768953950589691603795118932969325881224436528153046557361331848889701638448663920565618287649,
21854327714132305362505432413436233403290384412799571918752587025269910452029110610294218947134667370939640329967350241475642293188007729625365118934233203882759189639932965323256394940688045301153486236762149493054303032819933567571659668243501400277313575926445313387141856618702697013241614612403497446675710922388779578866079340753846928833847176624355684776580033105641075862124238277890906667746592991112889834807003483587913751414976275787878564024256622770690971929329833753561686682787297207620867982420681308800575556978667551760219871248,
421415586179738043709211144075757384474003973177028848630248953213532311678836801224725635575530450259440501573132059578602506244594008168913347850406604778328324011526391239630755505290497989935549013364635110077526029636262359220613058026156856555986634876609082820067832956955640459229606251386521248921534092671005676608871747864211802799667793192812751844831357017998473264418786989968505752245988782426087379119617206655424029417785073150098801004109715421267750914267768088066378310598913231141901855733060296845390849577457248476581872,
139948272157449322180491085206682445602760450177489485932197016054607506124483845104379081131313939157745059816724648631016302777670583831499919406547909162156378226193256068466189695217264402380444826711439705313661422776733376143883333399966990573104489799414973131058403628618591750293024152969398448667845809620298591040824344411263199247027555863126952382839328181568824250992189242341512997270680291495348118127932964842659377229102454833495898109079692864890731252739408435043180020280596984396384338043205665602500799936585606177,
3816576681929377027616245766498408299443081764456530349630546948520225430186053887423487117949128788279262490967681766688239879217632471446509839590114783526605416523076898814841650730679114479935483624650302097882730851252690152866670326872090469159516696679641908232792134566326905853388616795652531635502261937646061825935781641744325164028777624406808630189711613263115988289440780948378784664880162522191276271023037262690419817249419855878017488436187366301409369606958573438651639378504205726889320517402194140239674688634066960,
81391752988035513972609703899446405126735762749947682753915265709568055422844800557090117891247986674376242736652235043503179957074787399410871670046769300647701074371232674407205290353157928220990835291484736594001502788513417006368667663107135228892760829476318074648653545571669680556624578353867435810817263768307347453836400645021081416778255471246643309291487141102699265600712767250619937551540420606428391343842077139952183911668710970966514026824795773220300759802596164904011935778374392744083506355271162640328778750531837468069872,
6881695801542496587412436916177668882821078059398134625732990674773831245849997272235057185368864673461564891765644969812395364191879446171732988158273447757617029884846313286630260088322286426708065826161195387705498961015184880968902234980131946914686157928949560699300363763453965270751407876459375895583074403816020883538916493886973439191666363069084387133879485210854624703629267783393056237401437194466021071136258167082664057035197247045755174662893721508663870138124531892009569899500682936554689021584217544538950646006811571300124725993536
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked71 : HonakerBatch.checks 710 codes71 = true := by
  decide +kernel

def codes72 : List ℕ := [
76627223995870940058329082148437735390807947688096183060010755711187831963696316520365306217481099752361520738424535941995975635665883251499786817904926963541982536565927706560903271199235497358422725227867689379047391448340139233240884411187161032616154624543101576045735078072726589905599380712355031118536055951448936029573741515602894605487371219663332624813308618731328660117498142674124469876558817552286454376526810506806417859868036218096373359844692581596319575456117791744897197791706265526567945125533331614446929494209555156984865,
58777329040735820393914817851527410651613611451016592774350003530965640808975519929857782449464769845691698168811727466826612829091846037310110542209811157016200390153651415555477292887352512847848875655680072736295285358432749657204828967858924710953820596084499797715606052872209626923587031039764809828982605170697160740009273352586421372219361163982443045100777439274174358771918149549803983176499141624725332345076539082163026135255504440687856560050025017104131797752203297274701460498750327178603189449395875479331630218278033412080,
389577754675924022100569336389014355179649923876568730620028915583670593558741892340979678505088362628871573525273239981621683881073746289686961329242300140275527812466498521631662378696653123906506798421285709181910107096060728334553201212439531667176268049672730830696377326769983063169554399122623809601113839279421313132131814422280649818280851464266725685202965727274264937055117890583725945313255524114438719684117324416697224299910118526590324788446835029090379005209429368546649656230516384964278804968016027371126824043154104384,
2683873394430007962176517296468426052507743805658023171118978044794208814216925214331840561698704352583785598652415055245636429120374537320643113722437913818947799593818556429348700044767325623560348268516377041750738582623283189158390294943609523411590726468236376032860123676495921615120782259242899348883655332330802949750131203690634671686310889643335517580958889650474393183006427322496324344598142986331269414652130513938216293217712730763437427064554045669636505975941075515994638570132275539509598703815374043291296128809061618214640837665,
117183651644941299772268049141173038487440994198668452693621828534598452942220468990943441324113063596278697476908714197753367129460458492441655277535886746917501783773179205688093120698033244076143580517086713282629994735693926990048933696407131572521399400904866358729939623728438442655707335830040360760887460350280687829151580396304941169386718317607506484349545644786410802810642095685158173214649890924806500517807934882247343495168485397616851445484481858859655498765609533881869906129846248246882226269588114224935954096902917344679947884548080,
11533916244629169344527242483210542026112557260139653067356219717637385754480999501020372108034523507473785924873920928482989038546047596851782318186775737992596783676871729772862481598127559984290552617625060031296096308553915990064144943383378494577370693270555398240280675091865139658962976370343884111119764908924203964867788229897950553244544903894750602162731225718210111480605409876141857780770550579406872533055912498158060941899521486296871419996952506069172013268242754231718377514292643130396404016239531971893153486500051825299497899672633156641,
256381095272732490706663218803451797869712753226767858479715658538292289220748665879285360377908187251406723808238814718015611199075533095641884977068184148117375378936060630505592299999893970892014820994970243469999554758884167626814529063205040657495314828400746152853632408394008929654613810671542307834601887036283569469923636486396785976054732710870997176167418742647927956850784463221152828262508616796067965961959293928567313574177352737602539871501401798939465001506569131645105633577014475483935364579147417536804893681584865714538880669712,
984280737877985050524781036973760609357518235166177040748151394729150950584465386544217956951731128444141491704945109447284787569588972245491346381179655452096367454785409470569063874081235641326977113062200960897280423645202549787849860172481815995034729588664593531090390041322796035395431600581451837406536785560846032811899201436020076630442145335590316066342174518961222458854622853182644312511001981977346719274426990571223889200453508493512555805894284743442255989552863302884833861806801242239462828151634927481698109454282274504340131824,
4721136860796607601601503674797613051080683714977244219983960932594256879713417817903019135530791736582844228530292793143967668611725183216766426264886991004868007603030296273391543460262138677938202491766050199915225317198020557255516617160428595634706029813088029199611070866523985111724604294068009601128561795884905932708355665041005613333434567498437311120070038748630196291697016493705992564717741792189305757888428978893850189484210601527351686976930934897808892200610606314671725960899218047082047141077169814362351400724615636305827669025,
181969073807934214834393099753273690461161268612271478370806663394755960331887697918660022622046568295808113928047720454653204206602300173752688004868245057935227159819520239099588118147905533599287064066039165078827554106031643010154338338925257805661356334797055943934333452517098752320995920631791895676821916721274088592792995211122480816482401243134820403167742854284984405659106488204029150345408735594733171183699450315053631574426555584338931862489959242999359562516578175564254610076069859611707807399297903752368333927280138929261484048
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked72 : HonakerBatch.checks 720 codes72 = true := by
  decide +kernel

def codes73 : List ℕ := [
12084644459390317433187089945526609401325486356361077490702601445720844369211873190817144188912878630158576324150136125729628943386766345655467100581365310318449261298368399579802306203376288043169272012529790183968843755460722021877161458190284521117111892882220904726348318493648582506094829919834192910620376165328605083976122342123489224423375581003968407894306696684202083996829050696472701701281347667825090391992103158424329261770317505612076380912014449093882981958946585729989789113448611858178105909735453253703927393303586219486779492257776,
54405091677351202682289316387711382739402504572059720354873979647825828033288540475073926978602870147749344900993547852888613402456017853144392394930407077758732298981725635975189592295167764656758703368125223014932278402499883609600896804603376314626403072108031960910687428435464680599098972178279719441935623486408021062275409426157272593356132411113604354646515301355883127497767838314406521078291244750510159968147794925170269769310088097537345369774498051578989632773923821655297588917618346415292481078295377073742362083239049155950796864,
197629617267822700775695910895377046782717928287497955211928330561553481911867189096730309452833679599828297398110651177898939390526583505037506669042850207534278476241761040976022296901531779076597407615905326895434665604459318689891261729608537954979876993881801268639018746772090223084543436161408174981694432396836007182661705375072035538690021082837222505039716356809160916639366566373057798959731917293368535774551832527189026398274386910131145625225050680266405254730675638551268683283229129930005199581711040228453039065596411639861574080718201889,
109099800004848282406680985322280259508493216923056594102555965213365608316720716674794751007371176625374675762543854076578014033128743983785566009500774720743324072882021879613678755717081048681538948767043785540796012078942157375890565813808492884516050658632809946229062268255073101043466959035125514210116669678321390705926343690540813960909810261142838205333417615640349122488858694895805343483031450813278970967783444953246680746993293171813472665413330997758017639500114423028173355884114942455185099219736872197820930521583068561039083311190000,
1244565667889904764447544418066523826521634922331059995429807633480629194796007024650886363073876746209701159074022694462887491598582710665288066834795487409639676973680204102635089884545935858207598459008639400820390530014384837195436960125784607250961869888852722850194904348683455463583086327469180876190420797570983543598695259196744369056903481785060505831259911201998434346049207509296496151095432821388630321066213815476456023415095629451389774647380557885471565543166016216023415218428972209858745023972585667883114144640090127277019713368612928,
25991473450592553293669917272248669402018830823343252331843226558484146123848221883123343314985001749336890636955500766577024097827974490521412420403171574614789236134919253494999827090090321706872074466709603431229550339786573340055663419259188455919664482694487463069430152147247665474127949340236923329691656632137642108722430131894649555036182317896895312792070138007577208758717920145278049378556458736535977397269198807821392518442486027017003892762350692476363083466719440304571148981831112518048561461213876748719207399911258030425722737969320095521989665,
580407551014346903245613870347851548093678523986073099987069647135556415968513972640402175892728476099872380763473699951736462620828480226174801907311766455075451102339489607200338943909549535775133434559405520460417726199334044413673663199655830841709794768577640588644486456672410584971018979687348419095420234404772956891223680403057274904360193214713022485709606470771829501518831524199391529133802105434249557684633267732916851055126448262710276290247541800297598285076459399600764254293746262423693930548917126466635328649669713773711344,
94474774455449240440820825566780631178079238368773790695344860157368312136074201283775955803404899211358514671650767931268625247086950096080869231789122045153037606707534620842452705060987425899573442328671097509480181493510179430356900805970660033849282363792935405340526925045242092134130917435088923465591180037156125525254643184052554662572298873794576388312023052164654236601723020747260715043763754382672029499660082964113925131220861746046141559287522192557115962102420084383842137840894706004575534273643025863270561158101590514075874291024946875552834593,
4136324614204680518712222671324074900163107772113719791217162024644438363556357622742397797644451304030557566658848972637837680240349621618479211919028129382423562133974987853846003880719857965791105189387985071836360415522160404189373177480534388539098550505444146836229548904777141397878392739269419462301121425352564556317782192022426620317029502026960246644063909711220322654217550739814270931888293310135449488961193328467290909099633576347579889397724263885191152853273093261284766300387813248833101598352163948365377906181234246281464622119622672,
2337069874788645642433890814998301117059132905736471620638928572529783653534409217818915709830473871646752855578529241698349232818574138710138998260431890429700326094337297648200350216794952906011517776917847847389020048842956468601392675659683131537513886893007828956349276629927048637539824531898245639485064249577404235407680678985047730227006549635215346686607435340546506601955097388745093407586751854860873591182026188170970636863432893250150062398149856343710837289222256203690553059819857767823743940696235070525245279671548935767314416
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked73 : HonakerBatch.checks 730 codes73 = true := by
  decide +kernel

def codes74 : List ℕ := [
15402556645224024182069983120835208525237572353500116654334747490278856660913128038730240135027902773014067438356460845910500636329495391043394707714972416592070512193927611630836164467753608959000429512924005703295729457286642292440374415786025917709624532268559788429810697719205775776023478844135978305077096374141571316766556266946350376823299962882167069386797762978073922945830896807945533043999898803323791360666474891611836944122144259270631053620901918086280835674360192695386198848357578050967735700250734337585537735507592311670330748529080627438625,
1607767271565785888756946091305992724031722279771957045045761695226605303988518002087848659136672378525757668001220066062555907710368926847125606196677588702113940937712764230322233687865700413652974341965519411964609500472177528624420417135575462630125579309548856562256384073526852716146013233765502586427389870324388552890010497027361228106259769856882303235582339832363695243235170989684008771263631794460662937455982269090104171653671582110179418278549361103804025587972954153942828462393982438379684209894270976347354438934479574989881324050448,
136292303944427532881899640953880277695630374485572640376839043171741842670149367033386565293059006369158590442560528693619488126025359279992870171184596903208876385524246450035131470065998627728528464753211782629781184958855357949372397145709655000835376099048519099920981516829972964401434739539681823425061882772122930915165940105147034921690421039719207908135073388352743986673746093128292974799166322007512508156029350275515837212474147789681022152745997990233491237625096481801659665653339977476587535915188571518868632321766202901063458082800,
53594876883429136324275766647052893203286928371147667980616819861921360853710190386939443269352090964444763524721354533254083611720288234409394228406927363326293328803374341552899949371051023284827927161297177656626303720810802969992686994964187428860523067719744734466287930065340195936080246725007350063384115950846242256159461173324865679747085546037528306045449910001548867090860261346735834008859055933696942940277882134990289495984903604865683527163147713273280574970471048301151456074429591232723713384312200577254760794792258803977822688310321216,
10334935270973081850908616646232657994122990229505620800576624571167860588201092169404095302599698073305081211345481601182529862186397238448043972507218748188402171596870801532241346342316468056526231312111505105881237735981192938618822396651872112960339897501391754657219236244506055111054948084042509522914503214692585111193876524473001334211540919534147297112356848391575300771381529518172071706095548983953340079081379376346874518409732618965104383976928253914708158874403500416836605650662317382189655276300731723894547543694383540774025728643904953323578483745,
36321021739715503570421533847923971867765664260613882861558164601591862878282144223847425211977556058408338583716481444300491167214254981522590912643575356804934362237445269440830472652488913533279222163922641895099663020726453766130778320095387802125463306494734437474795845978436576364264346488960121366208072379922052093655663633426078653113893158672208463311139855190361009076617792248031236430588279429862182980731065251535655499202639104983548414548011333775095134288671769634314359667223099694556055236329785690307541860168626658943769732618454370008041508848,
943373371143551392480435198744002468290971032530943911998722335432265712487268312157079128112031368550649633165883833977645203761784091803108416745161103421492824351755814106089241768745646924921792163188003588450066185636268422516739873351332673363364664984091098347638989747952408132135575756351981826856898518140067097396917490873868682668229614488034833711403261634963788109100715708614817098208735135605672205411746305367654444144405915404707782989911659077905265772396749824521077977144092253725417663550826812590030548934601026022462189044206373822528,
192008089552988350661391330846898270317107032952723613943976522127164947035544895715696728399132951934032268960363919614571597021061988864514307164395804190220385332982428253391704857953413713204168661845672943961162264444921998596519174888434795162179935008334752697202553498443502580506825065012102741007588589479675315381036011597237672515824171510899324735078420943063733941931650621998763068648068692050815765671157731606211790863105349261427576702268555486523112816074124767902693177918056433610883318887212472293837389092740510973904117961982156240463997069555221398886048801,
600297040104941146923353072956732132021068766151742677888349198898507196946190994772545981576676203870463379618200354553936273994982865713996576462039794320772853105777920453436375062269287208597231388870753130119028414389028664705027010098392067290983793808457620841700286327668204929892044179731817656851763629101123105767528551445510378925833243907642866514355305872126243171726383828032910558195250865683717388055732539753304582119133639383019140065262556603636697713879225685617155364133512757650920538664470569917877567722416718350658818032,
96561605042939557666562640105615188954452751685850276583906389215902009182759254290475627595909515984180303219240252223000246026525736450688400339207318416288827614071371792693349463252008369581298530059719044239475786722341628530650383155021085653125043118803884765436947611669799630278035349682363004151270447336932584036757960445318826175632042455329269078684409106223115281506499519678179704238830130373571942026980994896645992975158509930682693500466513686692152339452339950001241509095815739975558861523109223958695615186489631443663075634699592396383003681
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked74 : HonakerBatch.checks 740 codes74 = true := by
  decide +kernel

def codes75 : List ℕ := [
147648834297994902704386364086486053160524468668457033365803248908817485041601532955991697037440645366146954634127416424161333071562084829062427720348667434612196869501507849237409767172457323220803658758386550964678013707931567612634789746044850556696735180233703611753983628480208191526423782096448494006890951303006407980649393086692501049368051699176876832553929715729441594884076768111953910691216333479506712326299218596496061055817307875399147169245321995702256122053152151387351218285698300679226534971471083311291236621952739165209120025736560378877968,
4247487824899159849787515180461274691745393619921559381834414433528014033765047756826499005267047470243573855106730795785130149708122153946961137653137969563558955537206632734562631349517497176818293086624806234854662392881778584465128191851245733416253496747023649272247706372780790360206089301505285805540932815905467964707443024270103482889633372198009456141418607876131884374344618465135716543852790269520566792448742059519788358534812214191419679484745318358824717719307948363624487672326379660303398512040587533039617983408756124325253946634141701468669380382704,
331947944084797495542020309161485534526959473665269484610651929021484909610173520047551759320180713777173972781030945542306016626515884193179380943700288993319769795935185462430697442398137598183666910573140785091576598998311008122126209887035951039879191840535062156410167665014371665152635382341068066926393082136372620427080201289607312333925809811652912820297850915124164394733850818195120972998516675504550913609219810111460894507465071880055300386141341272036911521740264143144483838562512184640433632183033234877690329971824405285642759310412419118722524193,
3168738774744686143242563553227318276842256129665471797417057564072634714432247266145384325723003648544678751829970673117989076035927137931871836477419910453465660409966434412471039353901941892064509162062111893695706503940022704174738371697413000012738976201297292856055685831280317068901273870590082941149669863921445396657484361773473505481876434772198935507234705923425459660537573323931228319060232133399660935895966367157128628012796302825333699530823520049021313078435847872706785387112519190680961383171576931224850024241731787849614824786860048,
15863236900779877042149727400261433031064431458554234329643378598267305412250853961301007506279992464831613058681762801621601334262365491304104914168107934655910618620612245002727119047298228962888753904195638143770144873179994077241692974999772814758041699229312428470936615357348246154133191757429108284085950819018683083125703580555469273394710464463823710534974190323981932417580663911170229329838494361787527277304485198656027401279130241285057873315757367628815724755800437859135613152762856488173725414220114733243069200936475649505356507901062179340731745816560,
228649514645011663743871583665965897430043752580703924237141139037486338063776096400181758652608812822411287288733479992845640975546125308995235492602280466023087118122183468884695796611343864621604127683400985457036218272772946375691033041318259641193394919421038514830620666457878885004074937624414810891455291865144859796062530699161496254522853215566527017986794080992673041378402686040707629542364661121263286496990329930591241321263478092330035693405341484477765179049511219003277854081006469310969524633638625267501671476379328080812677468008919257209533942940917424192,
35217478122716924558027339683519914324703562627680917495200571026995155191170645733528024513990904315634768148922708797352135591037878116863179423899262317906078737511880316956988622174675561737221998819105427601644101578626133452809185193323132132319947516157375857668846159749325801936961533671251270150394628692297455237760404730386522895816166752301824426310615720120111153927491568650428854766609350065183084339178333878894703449453633081563463753342175759194195712248443365356744611734602104674413373650618057697157849176541556051796895739942273915117957422776194810266018849,
5691677303972657652205909468029090052214464053634746462895913350584997505040362955045731204893700135654104775966307497571784698175575086352741272707846231836522000316721246278043470874006489600931277313957130086494301444011883751599649039072862093373388820814938680937509290295324531258374308269209941155036342252963369160306542638400302649011244390874059157969701813675961430208477411001930350519068357558138072388399800104128276006921207531879260239540529912972491991355543563514057425182239311053638578061710681865821862009203694149684022710258365780121897548974826442736,
9010886152475220655949582069576004804850999137967634513640684303271321993292126666988888643992273296056153615996466956869462839151954256535592754885526866608757132353171641113900052692490386346973561199670257258617818987215917557620666139868180121827565497591272613061544418896150770507481860219990909663307826052884799750989247940870937510382613744442308111556410540385302645191125874741186918058609814529648995074077037110466982561361699758378634162690183454890526577212598206924971571539321008067971013452179609812784045481770535841052566264485175062039159933125909200858259251264,
4018692823563264536678045150776954528592756529002907392581989673494616840848379523518861731429614349573836867921188223799125235845721736542691976909827431608270902573612609394853794615186019830955229852888895569766280722443057534364564794042163682586313991422314547810765408925847222926459484020742064671853626508259053283833442036229543791599837921743954869427008384071740008099045765842872620690715400044398736762681125094430615358336942910683030996559345226472824310544694532349676700244602773643201702976048795140199093208662756079487544981506229319707369183134281925420065
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked75 : HonakerBatch.checks 750 codes75 = true := by
  decide +kernel

def codes76 : List ℕ := [
2830176980749733454674695690845427593372716563556497940045868596628775730136853062206845640550674292166527235806698942900479103279288052351136145114353017499438360046695399445544988624453564304518311711706589590395431341994337675886918510402281607409888392522970736648272867982629179266268528508482313582868798825225299139876660656737926331197688024331115839892396017594583926795358424455793656866230972338280740774002281537590134090585303815629246730918960198153569980823774568011762681773549945009177794526161283042434341436887246421031135999624635924435528884477160837104,
549974515096528973866420495011721298370026632264763288066394672030742553709307369160649517092205665312148536289802842259441659365910550739037619196576818482011871847389278587296241210318750453761105503608585295945054430232109712479582411178243250933279624155609054848560353732283518654318341343631591107162228174660194714832934699731395532158154365099555837698987773395248963448645181446430225658247776343945279961017328482067713389235936291329485777241203902444644347303864131651548873773746799398387059960488948758112087393063458465476070931289185157496764845545826019826541601,
30884255932360349649364889191871917269398741099244265077257593358035333294317996733828469696106304741159272772030594820388654716264414830370388063351968810054642020522033336153217911175900142914109055061207471753014603365744247337647961897919970640172100243950372895348378864689615360232954649494572919473245804477967829435413199345991977193141306569659523822989484632286594758315582375199202468131612148803325374283788184815503998524772745484753566584007225057783766867085302527001285602412247496293700606394022296491437090179705180283418212796959963543383057389800364048,
524905101769737467841649053801007816906763312730680837538487622495384555986303686487633445875024888381974259595564691999522532689405748654107741211547044289099829143694413331047545900465634077389817460723722201797965350491989035702575024621535696324812657053771833386774230372946543880099328045762772121343380687735055153103666454101950595544205577407314990737917258616485350488654383095682668467472811524725691422287931969627709236387303835080218584360884111179747703340720297376301734431349431197046623204121883302691733816937507989177759330477856378199376524144005104,
320938386138086336229072504482484641193006743396710365448430348725293972234410614684264598915796653344216544523536969183892864115393767805955416674234001530475860119887720872018278089738128496552524657055398162171801149399325057394495682807898372440944902189787888342327067087552035454051690138614241850813968978902159436197133165982834916178223710183978987423931773557417856981283137223732335990815517137896954472717462677170984191608452322678402644978968218907824742686770894428136849361034081817536602841318128797439467803258368029895502589397736600754817488661926712374051901049592161313,
4096319808489353386307767944020803250429639505171482134047515763653216704873385963591879621406248478909014235391083940351192066845107186902787031148484367642889009208455523777630122617949348923962423236098333775541674021478916098377938648857736227868168011442453045242730028868092595490681181449116384440176077033101161527215192132161941381749311332942850896172023139957848944332173510595268648498335744587402369978623076648517355091674004683789466195746512785538203205568489374658957494253335806233087073529501780286167449236166514971866577359872580848851828924426983440,
643591642050479577494516221933481199905286398677698082152332421070573967372449989190362824167012557419271405118100621624391070519710910648739352417981432961246600399064990336674345534597395235892098035357897650763284045816810110465620393981833829280464985678644159555948483903623353537019946142449911606437258226954324957423501690688764581686786281883188998182607382849155476415743632364555678208106721378925875556449521967785523224447909376625022339071034697064779749650256468514864181930930450827660708866683134542969122641436979844110406428618458381127675410687099990429680,
1945473188588981728618556091463640702655154792932694579894545605456409913114853575853240191163740364669485928356595566173022581321635890543735349208005117758454313749640278823674325361815195757462822724796302805597313339795148485149839843573890554069108915331563199477487061190422779953740157846569957051653942761295059982237633648821545111860897851942678527062442434812794173309519792801291871212631165504277161388430716435633556515787739187843110749974262517806757633506944036692793685740562292006024090181928297889825019484327951075504261726437882380893830881577052790848,
4168852254753971495968002937566005328843320781729729069834625373642948871059221079771195994219178619413939036889969137253156983491344303992839893535741680517792733781401852228927928158402024541697378909492462323898122353805446728391852362635587559192973873938309605039237076038616501717008183926308927503789573812449666811485426795994609252729837950676612312229903004503030077831558831486076270846567851863489181675943977040414343234598778896383881618750653714645037784619488107468200066604464049039339394315375103489171106403534851828241863523792921462686650740256786778861626401,
12947116297096021091045999386468969058987476840791396969067406062981298207438046059673600829918539854371540316596264611519276369568063172172590374265139138339192128893324123523085347052924782327583925904973453788925798530336016599908597502912699639652828846097918989020791457519176205673715654850189979201517525728271660875265063342435236537881378540645939259653060186846609896452197929803096892428911942257965213217303065079314235017621534102343105538200658489904974846606692704630413340917122860243006950551596841770184450577044076697239798898118317358115157221664416420072870761466941424
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked76 : HonakerBatch.checks 760 codes76 = true := by
  decide +kernel

def codes77 : List ℕ := [
23473185497004892450963841131672624898752214553914942787692205559660812655689114145618650362493056479243248508351244028592842126969605009237568709980866485554386555170611811933330068426340229066188376459412775160526064329612096126291854720275069818615678480251989733977541703146791997320810078628107279160266505088593676789138923712175867329609554147268394796275123784205065734316659838887528961416782815009715122564334636054770761686237434564346829259607411467878618592141273585973374945088081600226476151135718431170024277679191849811739040596512301793131862280214719094848,
74231777143240440962730550085298768796035763522289665655701399029218238478603043271094865910777510115404847817528536780300097366091086151974799049729030354059041004208891535913998815523452122197473935012322900786291169987467198872383873854408384830917573598424768936626521383224471483878152685565557005191161758652721579298082122787532516213142211007792629577003368229232187494039469398382036733029106437962115929462015875089686714547243360853766521794337391822450575583102061955606394231701143890417804100970967892479038428377656614557640235283239233599802433471366654092321,
564699782810324801308530758390596283958957876534717434142737370472371289847741749543453044179803740497940301524731814669592568458631086216142344923613545039198149548361172363768160218549946830331668889592606113901325460630513028542341169211861354451110088708155918164756788202795963085081606055230214437385049207266981424705697574323883938847689907081858816329504563638625135042784414664074131974462768327991370538585342386100007025216843006481155771533747636780917998720095645719543695258315740177430174574692413201084554098632396463929550954284716602558781032239082847064048,
9502176700040656260440371841835835860733953031844375339662869940544524885065370885971815104732519878879235359060414417706515993099711928953244843967223460240078913677854439097408752418420263611637908672486924106841073653828313539409030672277477491370475073803043809187484346571747782097560344576163267846040210620548586753084491283239794790103302666072326771604944851820952391452441780224078377514131811085685712292787103273562625604037680431342396224321924752701904898896514943631856280148012558733757827218511668946964089535129311634834268543402661664016995727752618565950345994125255713,
59520150238115978108645898528940547191612624576819295728051279538207212318767831390715039887328486473874220919770271232590958311487802200884079623763318963942772126400305444926153423039299402060315666013446612645565769116059999318093632054344339402955656776294601603106319693966146754197478478398905625610294991863432978835879176623626873467474939982267655512010290418529872400816128090754812755242158663334872335242849723531613908205001777067953103077323365385072871678268312850406182306032684647574360088617235586188722626800470203707117169621126913791028263411002975054523787089936,
338138104524492661544318825175433225410020855399081011406977546972022874936628767739974821279011199208229470896497676365039032676506424639207120187965355775233946157183158590765279967365647782215498249505787217594421984857534635245333656296170379721175061275484552904911913316188345117246093503404455581792578803480049619879768850027428004919910374292295611622513711398885150868431334263042023138020404383433643716184683686120135810050349495058255380214580451927423082355739266100199782643450915602264150012562834462181872143733050659069060045175496587695626623940197302079049712,
7691718790573857640023881360840416907503568672678819706352679686179754508908443054296817985746739950436216583897559381489212897084740101921180628201328353769212670908203121946307822628585210855086705218546217085283166142570808163955478881862801633264816929062387383031495171578842468363728575267272725625651364529576731868908351197110719566476850990946564826935252779506157348970378438294113692799420135914945730172264853692212659342995479731667104911044263346222094538238750892478924973750174203496586495805167231837570370327533832438513698857698130371403248509963650251080670979105,
189659792857603119996657239342244957387844769270030819325132598181777020037941929909192989811909928364743085406300486244546749809552258382479817744332974236055360429973621670933807018444467463180782870492165288870442149101077341379302042515811480976024377122231652039114835957774426252222926664397986159127654925322194551914275911485628075308356040091512301971207311715000051151592209130649031810678159370105762639263976343807373600821622221093505654625345926540871623432626994774615022538568224236942052333342687198545605407272444281899550222432031617647169599839655378718392131288928589840,
3227678168332638469673095850721192536357877724531343683499351245085065459891158058539315840973978993706060902069168615523899920161819493501315724260286550467622784029776705387369053205972160164829134506081006836427538425134573323860546812671222502578162235857388155870656856428173827078270566099405655358720994134367310913357188536282538221628616630983857843585996582274911780957585278255749987130458821237879524704810269906923559174540197412581366662209430280273594105740190667214292780860913117580428693862191517943985415825268021412286817997862541767034169975301704100687763953668080,
1464543970085148758586368881509433317810505363124020542586765322527985677604986144072176702083168342717494815806747875457704075432236194596968775304502096678869195648889341538118798099181007489296156435070975433430174095482811785292392290880904371605414245626913416381277073564123209225392829088296274234471156894539383635560923114811245700799107232817535679721953824376280078864120346948849109223173936941388882275090439505862631607542575556869774283226271572837851536339565347011555816940648100419320329785125415400973085893394419275898415672558281491066612576309107588980800
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked77 : HonakerBatch.checks 770 codes77 = true := by
  decide +kernel

def codes78 : List ℕ := [
22494313044243992159985332432925751430316739554567899387990704199003073258063586574448560005553867364861474238553313773041654211545620579511992464439097945041463548353759560970760754455729151193190111503724648617158167347798985208471509179692325102890004053401366693927169831617715138896031753225600734491003393017466220257125247902272523652343278385424990801639345805704688768102177454915976888190392409023002726160935889676018306030687265968704056460593871830596814997401912011705519187956675816121435083604183988406572459717972691523748070610805238812671126108755714866024690516638709081121,
110691554088789199184668708163357888826905898134821919328382179617901225686055431767588493169811816219404149991806426463341213161777316751764568531720940371480580254570573499417461942696887415896422669396382052171887128469864381546667612270132453087749594586296625303352253536963650030615162499022299980004605845405250221006183875748884966781073462362789358744968930309784675856753611549488002134853811917711596128142854266237111846967477758735700965455418344290501197823088046392811738924800559867365158691747166085243623660143398776757881292926161945642891525579532458267758576,
142495000093910400116821562633286624107569779496202433490087007063355478761911134794301982913181988012637045093535464989799703425568019791159672162133808243350845189628076476256163261519278135058701949334734375126447151259310807400964412150036544477799798911411727333048316294486876062565490577360012158284615779765273829422315500595647937567399101565180873844816652670538827045020652880722242877273707003960684531787295450447895978516019082497327349476025595224085115756758611337290666048536532720332486486025446604019313935686719779514999948849222537359485257559133296508865632520485068864,
412568728831708772234045829233643959411274103521018915451148886688611463752766246292499481772548906160209507800789421077757104859265494564436168811700209607561256068458554148157225567984456440521207459491132803738189214219458649198770705811070111242282117418472983332973233059580798729759229726147101233547171581500097182669911153264383876571197716291639921735815562109961483125518510368737310978980266961426321253753453711521996365066637398252791053201987072284417717088668885464933505569009179062861769335106537051342082384213128100891180282363691306623914912614069031153180110770244362266292020257,
155095457439504866445991580775865253357388588387569694538670226904807872431618915249449155366308639934760969078252982092032715946167214614933005795593072652513817178075492025245294197412959229625319873152298862080785954492426217187141273803158670413695500811396151389925348497108848577285226934431893454397658198257185464035572794118565930462544417231436650597979078537593322469473471507119479578599775518478742242209374362856381638129112657753756218017518333661743596399908148839660301438494414413876559816133039346484980632231936218277956910019218982336837454023576534152610133396410352,
10690690873906922108258498627427541337415997821566036164271205629953912259596097917963425124310900692805421488531416445422690884746845397617292497304460727911291341322320282415823539534982277643447992973039123173409672314560949576159944824123136634346590043189285013446001851179241372132590715182937840329391867348163886634296235312053498542844053286268507950492070667694418623410610239819987645275508596678329833063750916199746238805926873589100223494629561898462372982700411130228950061363605099563882250129625627105109639068574116515644374912983165570378303640431818177268322534499361,
37785100179959404447150194439509762808399096986774717957082501689503790638883658495441143870857072414704088001528647360589821039712614462771797925362991430638187108819896390608714020497731794456269489870810268081018437441546879428939936374382386255239066154257538453285901312603613668812935202904590725395371922533391053131652793928633965117062569851338762983816835828631533032682314199805726266703317045031990624452763712866444799683105889592294001959577092779558462693249193757604940423012241163570609963815153313103453530664795789521482417188081092354059893342025924461708050070880884752,
1229343623738787903744196511974797743935740437675946320691541422505372349062308356424424982128326350911231105246287076005307271768861669562888311936933186561990346778694517730445432441378553136290356908870489952980650957777448605512896447758977420649481469891320549567793153561216868324434540360703997136458142319446448278247562567920892489923514255864868363830403949979367815209896829899533517656699706880094950319478035608276680082012729358739115365299781690223150084834068445925858161076783626234318229011114893430809985549938364346515991339800946551992580442217338003484040564127879385072,
713933378471110125955216928714241978369437013537550588868596125797991172032213804522231089806486665384992709502303808283524182807577476309261906244865427173529307978398352663656748758214057853255704431710956414177133463690468857611572690065502389147512902683074329874714254579979980264334762340981031640811018746918895697416527441501305588452006682934725480963803833498317557055029229141184240621774326836383057947489351025486895216862282703155065982396784590587806674687175490222869274998840221447654247999603339163467160241889534754477040029599799039781025563885720495564858888383487888485625104424838177,
56042080133211360231006102735381669712598844948451032516508890958040503638040079738417788187748902880477457587780511044353295071682394878255918395644495353551453253657542845575314788308414433251677643426704054723186366926329747861743961848474644784858369280970360780319988198439032512156125552773063017073574225992269464370291359488022526649517508193926068476711977504429811844187217288835143995735058858265650442350009906788894302652481780069285895815690613611369926760848974843842199369148480725240091555115982641470859874648496388260746191318146863155307896626115210718295111888229341200
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked78 : HonakerBatch.checks 780 codes78 = true := by
  decide +kernel

def codes79 : List ℕ := [
4018635229202610356935930916356832463019638043333672730196741459403634705830434409316963445736285923425241075264589853884441435177214984789332832228825657373676913037951315586742836946058950734230988037527267245547950016005323704471643870395295620845792717148957917574309717521834885070401891432884420021770261664974627855895845837560613829934955270429264034280185800223593960640149995404833377731906317827495309155498953895964053542780794939968013788162914217753267262094789976300850765652231666196980019878718295667835375176516251281131845391674512566103613126532267444506838103112002874507251696,
60126848324460988363289048886659511245381072155730762756475457398379311288112356294687430624808896091886573392210717764976014903756712219614145846670181475451799481663996578565948522585158267083306982761520952520491798043195213161653483129728341309892174336239968006872107719170014189202983138503516532332656565752635353840422106083115641443396243164584959101856951898805733495758167456910567604298487757122994908933774688009537474532888331542189605432824941462472881605201797580202169156681137441259545797376602480947292665807031249761449759703079706860423097513692839065017044897145155239506731072,
99342009824069637972695528918402141982262990309656697952020058246067064901558852613268033976486988052010522494265141473028028201306076247958405947149195375422522303507597474200466374429901975180086801159868697729130824477826179973174269489981204145365408325075496037865733546526738297548661000585113845912405333545987423994335414954400310323760080317081487551883021084313889136022477389700120761285962715293740604892520432462242000935533444259324289128730566621996946276997034146758466175654575210655640488744791303613284648170925789082288644475049446657737153775554266274373684145710113,
144789173024116576291483115709116273416885553461086944264090845254406613439537807588437149408167281123485847494310868512206161788716098698343441300724529713245940760387998008254904213582489262685349255511132359177913869577272844744563638047749809826619965942432753479914804562545943848270551935139245387038709681264024424216235138260455885056288042242305043717114572358668112576742683802327820382199512872768127441733964335329645087460559451660752188038327830510445792603420215415186508451537010657831746975863841844050697346340555110516558877182499133736505668087970076757853778001599648656651606544368,
261645240273979196772203014166344905115774632306480376341405745374185863128936935143987670191574749343377790808096369033636247081713914598485819337226164823890195068991440899490321319723395608971529796998170542117897629838052666054190591327773022189098742012685294436904112916483790084486460521076577742847989502041501330721412802999027067857992432474013304509422737709062414501217800192989784069443509465287202404302355079313155935576114758505103723802631134085535726421036427713288312455601018284159464448577633351022215096755936152842848203955187311194401609101623495778523656351097956330561930387520,
1217025175905174973970967582609963357739224972067127084422138687079835829722101138922978997775100460718777297395361109093699328424194920801591011828824435899347426732702094497618314309625753595216210135204270355212684364052601642747281597226975568291359867436517061914328946049724005135153618470144583334899540190294687429992091561170929026260872017348894325151265467501345085335873010817092331240320641522961522561252478611560578182632792087429074470963850928699717021127881816709238713520340825858572491298705405468769972168707347855146024188428522715975741987838573873873596387192623398479221253153,
6354314897803370786206907849109473838762789464203889882448903492503262093464887122068356213613633465728547962202545345089363467974247482853305367693567922471332891547284148243274719224899577718838478804099475782525108381935453098604316446016828799164781718256601213561060286125042938954967288475310701943365826823276564192401138898586058651619693080214914406675520313489384012366023442084977336674065515013222297611830946534632882426903745109182400062741278601580527385592219585629745941304980621151089307049092840758713183754849426349347518259972725704974461021487585310555768681432862704,
899877681804493629016647173611205355988080353243490985728628085994894700702079628637427693166263685086438275990617196291138686143804285563704156036231579935589367071900818204937033857566964400686537752617424843878420168612906666665323935493828525081661025592736281850364844827157152511472013928303565547591673779256786646975900317177090704337649494066014385990687987872480877162612995647984579649252477924807057582377688404945774910009172178376026183091146552051874603740328312974212222666896796482233283254437419824748381797970350117008795888104080177672667946174496045728070545698278722885083193675949089,
586584986318821040762328625279888625635587067783457991090699634525071486504807227981768140283122128551271993991552611990233116439002845448967027290105540338570137627987386992915703763806935040311581053306313564191231200113844536684142482055656608275286551351181963345984271132995388073448030084828988160207537233767091466772616407424747067467850284782890513391147424245920904029090870525120567474664886106790361233833965008797625054109570944973643114778208781444911876386805401021739821612056266183556888429262614655707742500717595533893109641716556195467348867098946813543808619510413747845830672,
113157515982113170199090889183752270998898361036849939102428159146987314131086194704894750413491626852989558479377216457620551277440472416826323891483293465369911350285260872115440722880817878484596510816987741558093540117332708743167687980665472847992121178611247465354819754042453318356389960832769976735181736615912808607574658767335871142300010829506184533058353455802424326912368231815274086663561004169799397699046733169616143799793832130335925435399569541380567731997401129194325201546042027994872568553815842435036761323568765172597020703821664939074371776673328963279707359184826698006777840
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked79 : HonakerBatch.checks 790 codes79 = true := by
  decide +kernel

def codes80 : List ℕ := [
164244756478062361855988876789294813080187758709188338389389395934501675345639171173665344129110285298596093343948569664072913790943714656500903624729245227842840219533995888836718212183841498128571189138827956305923928415202502382685427547733617495820267574931538090200075806721541359509045646293206017602999602694132579232407396822082847682750006242605274242735507127806479490809921778922015513977198109078276482758501076381155793457972451255888637258772638066139855865718852911297757794956690757085362664724224369259005785721368514035361635953705517425077606596590519111478983277471574819992517928892310561,
4150159071435681215113804260832741407006809136981306534627115062202815237424917074119878233446263638447430230393973536215331600811340411491097929390570459220979759670569107292510120802424846735353897996524769194192955461750258271881194832603780046228741833516496264589390981217029122264590380248513718135031616420378355607373304438535833156734733670173051771655085377190911865373701471557810819743141104165114478354000824364659132161908373964602010146486766628722495429012793248740150572410113898738730029748269690965439909060797038771769939699895500554290774076090893159623476052995165027347227694045200,
188661652745566454007284723623093936057691302872907169442009761118194761887638959190916841524166443114123898738386111959812201093323865738257363021672327089780514046828404620964731544331233366343880040052170707633254534922551327569267974106524512901966559235734616974586902248700738930385708207745743528411752484325909032199919727739375362636395515564644997507078701581642890796335249850594910410905252940996825196982898197692206668032758066802251893276432071781050514374872713925668716687598802163685977208592408359400387763454672382352038204546516541427893542436455502139536171556748663488859066352,
4984917050928239799204203246179345076669671980033849500023199855564592717010307046573443289613628393704111870792799239936097895688846968535848819484605573937049990714761390666049979169836993162516651348336356482992515199631245556099741951302959922574302354376391437729613207377724239259001388740767705153469556974861042280214882918459501639087191899703791442053765651676449374763738371194509007889244222318366392867417586243833477491273464302748437765591147661584659722388672684359231427629132603293442299881528744766974146689301632241632784728669261303058867330087592647304595917749926913232931363872832,
889552907473212495635803421862813417380966112989649659945016661070362824897047337825824666236445633077345272827309403805949513907852593933164791527852666105222996058819027021044007710962702203950718328864568773766005930063466156948008992458021506556184069214510160156848308170009288967014363490787242289983348200249522449012684223292052369100468920655326961320126476118023936723851546235221571964557349453195604108195983422438931898233058793448819816566499061773329504620575521498291813613768473473895022576635531150650272087064321876237734305459146597568195887130710424362763600921858140589286433,
38809429403826426999257319513026469926268214774537159168244619581604795092024584611211661064211192719140026095061369210795055849144461219045738912219812656885044989422916481756497526724615095093077821152810296661784389471543556746528410541931944795860084332018038440720789110308849258942061700706712019084167435463070696416123687841030921508913434170735815324018145137291850971160719439813701254990744640146035408229250880413754769300332635009189306013392134528512672452618308432263874853730314298580496148820225333850527425430589204358072623378655204062907677044993712004492349324086032763697639194390994866160,
235877935975407855753744841728717643913747277606834230245617293997789484347958218959862633183318701524200962171647295974942025634498503414870140576674699751031303853945413500168126393967587203772120133704234132311974849597391325086758140816661220921129218241090816105981573162092983969174863961898994010549065108157927664434817272276284489191717635875284821422542787224665637896104638993532811413410671915429148686566103398648160268343840448405319948634121575401325140037340683059167764197147389445107831354495049211019455956182354248047864718777310630812145758018333092320571049971355353254106871222263206240320,
363874667040389784057403240094837012671438102502605819309725787907334301806120758716082356981477086464288431326729213423849507619431289956485958681447370990619323022376390115112886565695882660825464865598686786586782926023586376965015505116833572987645115396921444076890104155325300354466542230483432257551157047333259145840985222224790369836464830543722934567665155367047399576103529829724229628525555080715167167144637530553195345191320649775265537304307352679909876831931528731871458802630798931097248658565033967131117050531664594048065926128492426395006111024779324603166877931672881629640179713522874213409,
716245495539262612082571798705357991055756824475297413321565494863688817299386027097093684525220859114756708794243371897028989260489231688642712062829346264231024467902624500139660197692142026711003477072127545367930420677320727877097612442772925736047216098496681043131339874784362470611567846970952202588118603837806704754692267796124133408169243239450703274998931898834289334571310911440672188967146149868229998978384062652492908135399974366549528632504134239433422419719260521275732553816642952736027793755993860885023380796954193307297996519125442161654979027234392267048949093990727573407919598718960,
984485676297146776089701391655659466648199716347562447101375423557815872906802319990886318508370207187892738870194843424364858144727573900502722222456779397491934580677887727883913357810462798450449304474486341034463736923670926877839601106297132443853730790625381101934083395886865568059253376075615213774136987339475924239185745070387426629384454979408500118497494980094262385460126105384324069770185076252317637274858308803028457935457839190332614583543662487102144610477197583168614827179278368876373458736243322595841879481785014319629356839242494265528028486657060861597756568694908643059827299420546081
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked80 : HonakerBatch.checks 800 codes80 = true := by
  decide +kernel

def codes81 : List ℕ := [
48226039985277625479629189280795445753707762466354397955783582239491263924560735725647510320589991245167564597327943603508547927732620178793909398669646484059761610120143785366626862977894147240266223148433131033867703067709196728955813501353235846225101692708535343445283780970940451326312271729483338271558470902456690827320791612006779385425035520602893072760679538351300349681093870578843726245810953487988731782409462415067672078102091155984400074160842647553382147337936119408169951029118184694562979638083003812599833002228179231037393454286677732909348301285847254029026612902819431627284795305656031248,
30482491609311619805890023395564194076225778430956042411878911604946308531811060576591418019629907456599111396154042154716818553757663262398558151714729983830020469445220566884413373360965136455511589527859423834687858895632806678468278472694655493570028272334843858777532721946366299448769490725601974677819097773582573758380794531132688566353588416138192537846913836830115039745970923433706385590628243686648640868520872516352091283441280517917148749149208529167070755282974611284516469114004680562304748257250781388536995431279577730173792516475761236098371344296339015818721535142114170663593883717616,
44254320677623977777903874232259363645588794342586150774900789309757516607870442861452583975209442558659215341926058206052315544762132975738057571030080009027604744150381206799552580368377202433838507685290720720923283466081058551764712227607504983776488180752595450915423795574809889468294256881082821620399702788310814259846179824447575271202487057974090271779054242890461905425595815512994296401643645990614771920868373556173837289826336563117009838381256666808332134169674108950176286049202076137236663227896431234584427898638362923705490611730373159154427847853704810197456930457108399917508782396023055393,
1069385606698876213833312056347209538779347715313538966783260097356720995974038063632449503260489598648330772937236647145117883646057838169081577265454681538390792072879054872908231451338442094864102434692361502003002949180623065334957695187814620137087074513229272609188900163950088682391620837807445848045739029969783594212308746112510463651642148914918366455276643518721732769545320211177144460132429683218073510114972281495413270467269302684754135743275319674316357370519140127938618240615455360169658465107050469646455359031805659449217963753970628185266601703380852876263362363595012710385787913345040,
131127910608027591129944452532305090607225090011289188090696007859221779153682216359417960653005535509776312235502047004454256422275930998013858485788886142210809090802782019150115651888537222032609883496293464298628031982567461295599886465326257875353036587974456289249058972609514283361191985416302676150752841960021326240164906075428262105736714558226419639644887978067748458893093779819482513111146755022958955993030871157443581123330361040084678847792471923545882514934856797896870951195292825139173018389580824359786873198259290847791225422316889996619836612136801984032449458008475378278011070462621850956451824,
88853473805990408387027739309550740758888223267105309672557309466625605255414245547976943569236929230323979719933062832936000607673930097735698487453302810322056776075697634741872178108251885072163813553661723480012793183342724407676961359901656605004585247017438159631777794810751079206108659606498321594434619999363184269892193338790258839072531502631290083760114405463053780874723727331108942024841781721687311513996222572119709691736876740203219450631824516923372199707165656835019164785406941534933858135144364169960181906628439837660058422930544790048994651356470425377595774733568967327134228122601054746770530368,
45452765072910963200539421418981660865553296083703584336813541907252317091687162947410899131716016462244812074753609472825963410290591421402295913342287072569005311562143547535938231527733673729614598935630478994622847609921609655106255311932517077996929037250541706909502944455599875382401964030811081548539032037891922726664014678704416578046433932107676981648832803813904927619745944651917608526267975741368136803933246103699265994929608002796306298988064265420542404317061568929114945139783577218863207751831684152546257441709888047636754879316540917308046249775516703006492783503299499038892894546165338730423329,
211364588886878125239419991088661373141740319850327747633924935765074895616919804902943771868239540812599490083648068886320921636801473436413901448677173466817779148642558355995036079973322367549098224380750287395605100137776320539179902065949296656013910236227898228192718955044167508001858871032106876446499803152939367194043482326443318704508380057209844436404452658848842752262597077704152505633907612920466281819531210783008657289344376861011099230235432956537555423876658899806611953529602572138044898187059034512914948991815407990892490324473503215367077555155879603532906017859955597301499573555184,
169356636636213786458728126341822472765689484924280411030517175876372010317255121025445596279163012999769011757372102579735316185610166360546978963076926489249349360456431363680521747120687001864741201939630328540333976251358786011693707726887035985380307305562756916645574239629002887020859390289110733597290765362713114141487238204346395223214294283750833764296561984914295535607495826900534996146756002581918578271098714644360489810371272376950959298252962785870318864546815748941599690637253531382718449770671812273871818330716787495758386779349106531348644547591870821397449294100015827340334967773660179980352,
135889129691147393800765605646094689863886652677643691441758962580008558245879129668804196896635776469878912824570587337699449944444686019625422559095412168717129469401001959680317592640455954926377356653378540073012831253749669933515721021284733030306852977615792753204594132735492203306489648891744245546523431945716133117225643927213401915319467066954079292781560547276960212978685293477545593589355728821609007168952144218936672684452905373841533256959759686652286903951586814886128954379694323126578364787978539995947066709904735514775995437249094761967093879268326322395796435864261664479501116449
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked81 : HonakerBatch.checks 810 codes81 = true := by
  decide +kernel

def codes82 : List ℕ := [
487697550914457481806053480254340035858712308256744770754673421480994092107688323436480717796051814087070585136683878888367039392282281188365502708511788456730112037352312636729597982662084956922543832400255450172383055591787810132015049250816444234567582684107760568194098346785860728297783130541826868951501152201904477136459501279925575753245035705785385060676679432242832670796515732406072671767887249020959092416317548175682501956829113600962096825931578184612521381810887513965089923270184141009921568954756541460797941756710990553406963473635341378434237932705371846402734873014800498611778796748001264,
366416783649180727458234914898869635683545480971719424867612315504608619048816652089133284075051496728890244705105720736315728457341923684039481531449461790228074124807780987450948892065034232829482643633865242796746653910050403915710911325130308563894058517752398138785061660815513919825925313942866120254311618418744314393222893775198533998253636261098832757269510169334972227937908251566118470985282905545491503817871291668010930260688032542320782890883812153291578041275321610744040884940684860374540543630545832443443771705992262334149850096471001257659433906940604494259593837783129098470391986746155027386416005981217,
2926268672658452551503982606949059060803264562833620426433100218205819001809264861312787793019666531126958005794226309132198028318245683792494801131710331724566593410325314515194011936881419349378283107026714905273402124301693517890731631100167203614966764422799519186717466238819571055264355185263293467469986064745321777836525143398098871130186017089727200810705389921531452526152517657552602133786433427395053074332985322314365344292982446179743943125120542534572185794753975683164484194574663334096427291562547198121299274505795730804849676410219088290964763591450188833790290757160939967110459434713124673552,
96648104418794195493921392451348744490086887203084795895575450474988613957906155804970196222874611934971805062453418911255184857724955054261320727959258465291590630413042024716537995486264523282093941161340827101154200119516472698508368455199870321113646660614681464534396690247132828047671284159688841190650522018451773506331496733230457109393928546165449676923414166436443720682985489762165537536211860589018968769882010006761134211705973824010862485373966155514084637519012100782815646941221943552713650105294298214548505939917452737254803093190658540309296575901573450090072490698096147109936524761519290654556934128,
1383449110542644758941984949350375717388763460028612885763881074050166947736856969573187881167629718721474693780132252885856941090786485107200704513280458335264914100200907623842542837955496629321177999289352824014616149737922090303620197415935039999698218438055776192669227127455368667541742551452270483150117552656087274442888445917764756383213317097349910138092439043685484304993566380226676715654983094557203835099309670911045078680832335603921864446765532967181805729466466323081183305455800800717426182239707904343552080859940685965132430075220673657347479656308275489999341404798132716599718917103170168309570453345739809,
1781964733689184171091246631011019819998889893957122470095457828639267913702804512962946452803903848076029139369145845278359249881123575211686442339618055163414085638303641761127081928946150751923388138920832816927876663485948187759467990220258681120614826892204937071788323536645304315376082820180319853591146307677576402752371533462420483728048736910215122583627887429712854925492990505747225392814273470718410508898626465597251408684247229171854608146834271850955173271469204231010441135232903457955063849612764841959766537407880138337886787441452370334327419568188636201674167208734760086881602519588783890408232949776,
12275585849960880733804569364798296687133815043488556168429561472646804159636636510357462323163791961405523769976998343555322978576990997845971988126693586370998493538746608395714990033480911606520878969851881773273412158910645500025721532567785268323988782249336948210498242761379675610118384568382742272348182638528201982368981024643579432035815931444336555450326693022037370451332600542088307821070316559078208805303590479800442560603845801473821286085664387249473919472362867979177792186182724635506478833052378267105439980720676084065732401449095145244413071824111027222249284185356233715635620145298803968260952048,
718172239042658175745459431045562026022439904312236711376262694517430097286495013169882020811745079384487974376066941050892008926570084866012295570746582508642691404027123937914635900588581478413946006005335533535435777442173730492086959228916862411024786545631758170328808994492001455658074352334395187343747740637392873438759576350851527727586174495249155784225380236063333237621903339739192691394823435735810084366603609378339709771816425602625978208572383113394785354256867616656835829375715385200696067633696809324053389195022016957917629024836791682921065693321183456102611381542347937917014746120317803274172974887460928,
452782337890401450952958662309453081718830911198840641343271282075788534873781095776593225647642591450065737458645436930811273771208816736172434991544451148300536854345202468686427560526181294618264704952785463597490277361213573890762640954181105884308586558111884075351713287046954829485977968328269290009933199587023711488325184557130047431125435058591441407381978632712741419505744224849401092186209977927276563195932234483998743795398050135395037794891795161886020871705609088896702243011857227600425055470906328899474261081623773834458246446302945032718068976312193163229944468012896507748887993980760742059626610141254251301771019314209,
93053508318098904530435623564400410146879392542129533548675734629219453299378933950452713519822989824974860828973615176463334803859779985173797847165290138490237849553531742261336104094559740101856781143847523813982585599579842968280876576725362747960510857246536030762328404270321626517578870125018953697883506142238249748053081128198284671717021337511212070498484624616611294349678062854981322772275011636764489888064817245176177536072543229501299632442421271410818563640995247476234456855361918735903943896300325621992808939257591764141209932463366663418893640105710290596744567386426454513571516228966488385812466462871536
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked82 : HonakerBatch.checks 820 codes82 = true := by
  decide +kernel

def codes83 : List ℕ := [
349918221947147034942399818484971639860925881695780029399518980354809111821124436683468182278414800191808302814789814712001545708563606238502216505001690752304503306930377798127433192951885118085531173220229230739706652315830944335613840715448456804028947231756202050695328316372486345462895673234029940400732778844847370180268948132008232292550947870579990327170206576438245478442178174954164303993692079939608427439337988232499552348257416686062337551033160155540137242373966766375994221609334374705561375562612525890323356897504801579813757262061924378545553432695971953079831535702970813167411628361362166746432335896640,
97614179585183209697833731879401622416479471181828173284298802914802574039778489208750730516355244503223493300963148703773952139195636045105950204915491089195725760325098752843059221653299945139326480367369959361017797485328036088241551262337078880710651284271979648269610958311399874245734866029699222676383123042461379591563687113893559716513158363055234476763036227802530439161850909842337927804268630949330356429649645998058309291889132957165169744477258241564336791187075584968570381570925544251622978252187610422421503753207962528570608722195927024724206494649821525338740879868235060434490450890815167307728442769825146627105,
2003365870428176630727360675631370823649789005139356944029318753001441439460128331565305376060840680586047737572282998506579878103268280799233048303348176247467927818415096898258847175528547385287629356289513432897763236187461509524257376713239860387681598026393284407291524708375682823430555363298270542034719554561899568746012411053398245732279636774472565615481514368318246395453928398256191358444723163549820270724994043928263920108638715674854160233995575087468123512665730746019711054705870470148159985384859187488310034015856863554685455295104118532421044580405972401817178188630934788869397478067024407023600,
385735999279726876302768502049721116528924205908125963405954562271438924262601142258678604644367645230754934325629901137773278086707610382374062456832565521667649960064404208400668398628220536500063016985874097754562909660941071339405929869651134647630427864546602006905834527930502938624954256032732445105968748293742125305996726285535593431529035484746798802205174163425093574254793009498425853808008391765827877148710202170079836562727338300196292659484805898401385853301316898966583459737257964457803175841034633892740946930053309296365185424457095175097122380225961233976966768994848369998704435570638994576367208869022419039943730209,
18853463187592013344555124839975611859069500080045842268239673876409504092486703942548025618226112247567329323934171211510047902675964045247177871359491767266482689938292954914629663736817261272203977819821084091939050114441267009687731734544989079267378181780834039651122524592223416388733319924238049291332500919152924031783346746058113247240034430829133458369548154227541428368776699290999643084176313269363010769117655698284871972970411468225829733880632181488153060344672186630857750199092762862859813853572330634096428476689090155351120754714031733945942680035737300196219915114568126044202780265260266156002875408,
9799484844010923605594498610099334347066210164274957963997104019556250533739653334078942708629365269580438660990119789279463970138616003070139712763139785111220496480589684176408247583886595341565749719364150219993470732011099404866203637002981233159624781780131344554609742646492738585674129094761110116773575924386147528491298665576916447739495223842055884874377686259045965563477772255919377990495760169896532290429319187567691832929797922733897252132593262893731707363920503854736914685027718719719879285267728532423468997137953480081476314246914462824630137461776859820937603224442448313792128009486133097494892386439152,
657632825095061410002214752561880721444808014652987749171051724305519500348377265849296108018912223009241470514825350300624460613638706295398048011926867528213065641128919954381951067007038184504755761519104458495725098866420176747531536507748245198634783278112139044045713788396156588781152706426525447402675045621326104287457545707003782534920359639313093846478903615383469553765314781112558062968100408225878416839117257253791811035622920456906439036442716905304056769538226224535727488640732099306308024271365133229973540349080709019272673692824454721012319847686576574081944894826632881393107510576742695600018644901708269954081,
3399520506417608535194295062019795951218677570831003495501687793518908274356081167409267474108872712455409542978411510473518565410717025548255229522638684703808981912192700070293376526018807109521059404353259902374375470543086532868122039237282448518200268415240384104370274189381765652962436925626798859342171549734109636461841049151021549885548677157075806659126385836091518115737570777789604603985995833721009304680723197306767760586156062520688301616923039016988667800342929632265890073770543445225536669387578456253833025074417703308001920893026664092740664783627769502016070679518266327515550227663558151988421488860436496,
121430249301440229562395410295834281657958388786747957152376697938845903912807344835085105185829726580620809217567942860907738091968705889210878084789653248252897232879031988808414302786998945600701645596162394861258830110140888427341561153262462270829104401180327962511767122863981209116298969691936556049788015835053981730873739606700787984005293706683727097796899495135371825579473728880954169719560562732059609397798317774481033168479181013999913440467575426411833979441319496616315470201770968484457219429507388388693906409072340273762714878077071583220968400189397522216833556960454790403176029906373365814105092378608,
811180648498577714854593678284497556098417402541422928020616064275133785946346118737866139133848479634622313258871387814928456017018800132878124613280264789605425450127185094310495467621198393283172503800404665349150942944149843283032896992219182019155876358730345512428479791753692142418261193185940381814756068175579514798419709995559886670569102119611032881710509911679858419307155163592578222000885173781785098500356733882949101954069618177380680368579760448391177906346931796303323562394951775164130731323953063346162808641298411207308441711906434404710053282420690290643872087485695500166188385847420158879793349433876544
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked83 : HonakerBatch.checks 830 codes83 = true := by
  decide +kernel

def codes84 : List ℕ := [
114680121108958156701999239230114604359316359627709228774082219057355706925086159357360121451903364831168834177998762311878837201868207684961605654269939248422129639287583765337798866844168290972785380462199900627169721873557165879635972804671334328390257823284820028534355111271513524662963042569445017545410327647050212153243491650322823989370045706223822065015770684240824756090518410318747037647575289355362088711094768974697561668991953201989114063967017315804485480943433745002232062024680823571367021007546712991084153501434031374388716942254233073578152096982376838111418512085637247635042414300989218097222733816865,
9799467815472660077337088100933858715731958658533758435589616960087443590531467911875397659008535719357416653139473663677236814730273641716476036525673500509885361181066432020703934978350311678586676844422276006778236334627746484121462015646253189205086216519730978748055787017633432377855936206288027052529330573758560295922157775097176527875295532853660557406586743552833307498747093264939151011131520832724483129185193402389116183985532691317072232358781146057447011618860396852796950625568628537437848072612543497842744828956947079451434040590920964833612799764298025803242751166687881445022453601955735673759988188172272,
3274828721455142296217447560124079180418691836736588672074211670944597652950957351528891485029143705309127641644169123053008671043647852823345562712820575403509016718838104676073236706528825803765915620575182245928305334590331108042893699752429828481610403757576930855186429305342069380876054452889455158877903647879378636035046574844023063851264843531338500547928504765309341826264253631630880708071532404845445201653818087394042938523048323474485244081852095151622338060318040951360539442767202661484646836006478295134296993019955198983378944214786472215677741468098989636924704866768594473758783751866121516856126266196699846523410309184,
6019214042997835629614179255660056487564091701602332245341720430545133972123902443689684838375668506758087276317208201933713489322515538643110386651618938148029958805699593299221860513628538892643418774568714793534073716099995689220810602327591027935125182877848311509488837520549438998101374068444651909687863523182455320981683145331095238531957974102458686990841532429985898159986090793651272147644918543677257535896303116251447125378914361527755291323998343489671637126685951298117333632064509469809782367258190456151764149458370563498205872420890214352282802348378263619934981484729153016297743719350442130175712192823746870097450394657,
142131270161367171371326863634354010666899794177703067029530308155523049602238827655497442307474186341035532699457804548303567887285177165350775077313665020177906693788190422123512533617814541499869300430518478050344552236761130884326036011301619061316647110047009620243493297077820722688927458191301416892044677854007162096357893353570812421974559701861350538086214255795659918452902916029974672888553572307036122615868025280549309769567225070140443748324823170289574602243933564278542168579177542189473766742430143408339209071169296369982630451734854107161351247810020205735608046682882357376786075401529583997276527357577169049338373984240,
11046383299442719142529479212314143057446931913002763613184361232820323199961974701994801719191038579848497966204056828201716515053619571386885480743592199566590902521422462198451840268576862958147673670082134537414421806474240780703213986956071174780300002743889410512281812245734182704339345921908925358328071270821578192071276937787241612227127057304707756439188323204754337655516489144831222590885414587034360447393411106188463600288855468566552488497216380330621990671305659660771545877959887550767312084687433953169516324573741888142438188111406213133124537167702899427337600568720102786324777946838370616416395222622545847067681,
3421882200539471736570061930818091950477096896687465557338702654138065625483902628118810037319035294539350791627198733691653194694265996988312092160088222267782396426558318989253257771423021961293510254400570608997835009228317947064210010002808730088208841483471494613702661645745193704858643618616523880226169417507261904947804569628839310307177792883828681721967625701334836670236041598479421773146119987736646611909290631234903428257791025231213966413207619950689614912976433451116732857601072356218943535195019495572499947279440992127512399568934993939520102967565287466260230214541038551576513916994887939428379877808337114678401040,
109454797896338583865175696522106524630101448781089051404705980631829336811623576669693133665069426359397680134578281842430211427342776222687393146245510299336133720653364963132903480063259036112987185819193885697191118152044692395666581198992846258604713122839289760666627921956118735312911925583081658591735974340076324852392523055822457091426026156170611363636963313582442013861715119425178376818815918581478955605823355698863958584181556189590413620755284790634447312403016097481023103969274839283892259604173222476725949825400356182579678033669514123910348284710260994197011466622955432403199032813887639989018954769443144525090377712,
48804870629402369064583477211478259122157296855844051686995651347918239531572040776965425247957400841932191680934402346479081758461290652499544901956184364242272473160118796666884546225221912135566700219400155432349797964353055323048931589045365091666464605423650922451682307797074794222973838498024641880102540645841092509595326194122847042315118136129094441364045456103395980679388774528525672185544723719153361241453467493360124319144138040126475979113080529125488601428424639454263677651666260925903478418557357042521792360568433210204652215556143242501071144157490748171790225160334016171233761622726698058854307816023813249558455329,
30368123497231691379030113792923005928524968136082386059048553156527180172672473094784644881714020439910936082526719889465253849598119867900569635334253401024777759073091180770255094778045407360926400349625184200701065285093652716651309420490978373488373376079706197742565192896355814882664659463846918135437300009847599056284828985027382025294206627381062899925804269582349082838879032308358403188736276581231568177049281919393728096594621780753073582062583906894932951912849038305802983256618503959596606714248004931982144219970345351276347426965708271807050402808020424757373815349709783588384321373970301024011107959828643308788985695803408
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked84 : HonakerBatch.checks 840 codes84 = true := by
  decide +kernel

def codes85 : List ℕ := [
97541181050275209457966343550111267579204309820392166587926913586642197097538024795047819620061612680751876618905137271001338636102084247226832280700514157071442526528860281558154915658544347855457985612217628357356322379101776757210976164300040229920428445142717612601309258526321980562079647454229374076218523015946143787532141426379260908542391465227085608347229640328244891359197305211583794782471128056540315211598745656790975040756692178494713486114418774308817891502506711369294853179340150821313574932662884000863263100518923419601725301602775804865114064378977902528951562160041906133732231451940970884800353704185243775683566809109221360,
4349934059372335429640914342586436174413135776862395145532954623591507049618296155997580368504092050134209278953667479400617183653438451239527801315260499286758683189431743116333492289120913487770905760192970660484937568646503379845608856012039528533750450037783117090173137959243557278012482490273206282177544551379150482436459001537968572520261947260215478844198483420449705994757747774119391736036873314411509649432491294344923592332273568287118012811466253814308717340881185717687947659495666192596353133314420492755588317344791367544815637915848224300559856802877639504974351869360722633177016288865513964460731654208,
66455726066997766314038461726292564832416115705874919094699895985816542888706421167085444190580165717312622039574673025542720892791581741864890041894565674026998852451722140456501863183108188955920367555597509746313632141926183136396503067271408806468477570360207349384101675161646781280605252421615701248317657325411945345388111079086941450607522166709694540581650426907906093201338988530116229073891367075056888468428365915888355889477594765477966342747469261242627085137322248518050398768873307336276043715112888495260745862509571113131288365423975766617295606542331200616903040343094494376646985657229684700179297317007941093830976545,
207235206723742826010503004603325402484227316824482542192824130914889152601992455334741606940831555220170289597211219045972331070929299093376063630490129087360155338188101360009873982611353202123528732682149555999920549574496396362468712807267146355902308469380168839183975952014451226737956604811003975748937152616111440720251808247016464812634230398284288509639686415600702767521160208704314217356965199819056885921619238301565359260360644754469765141101764311490171447450601323371689560457986715581461834759875715189347020161476880232517472093691598765251810227389166267636991516086317987278196031577104049843054751771704854490981514743710207984,
228958454750225069249994661243933569159115473843254030187423205527275880774366980347738719549724267553622911149411568834272177120129342651652215132137460488988569497120559627999841752057935309033328916321088155395373313160080074847525938871419789286955419334958948926983043818639330772993198167620088498981943265186596659656787840718463055611104561583923515260940345398256728712297207339033977147706095183415559884507069837108095271330017883214560496508564101381145510389861232060587600916808865292993663601068758979426485905923101560224474081509285578241205223799634958468028804002075259835825761190447050132804272907124623538360159391845749200904256,
525752323623408055123104869927003503597111081104587401428505830742909025646274459275964980088810436266057652876390262280437732219484323193122062389254407309047027680779143062266583266099315806442851585372595319140623908454602299881805088468605629180679148046392430968040544719302321632214023770184409025456716789761598811533242529244869589050112861872152633847260984454209633638686931482592985674560472450007174362765769316708649401295676862661995228767825281735063875998454051966938287981135434870445260898308369653353907646069280367051643893455410862329718871165294134198096789809203830732693993860003053109983517956084493788846423688635425,
4986373054216324585500667178192992693465606541868340604938240492333124668817394970419325086445600419276083737433308841026986195231059223636397727101605002174855906927724634636421357200573319252247198151102225704290320796856151924809136950038063946335146938672400668521999643356162620869482028927694911598395891645094186467105148685108802401259541305629437457900867673655325583395670216371483545895208279580132361972348471927348507773019558396447123698734501312028969862712358507872821943412544976275779737415289430551781709098178406225763879687053759429576485214046724475704567459250611610205471077657471917785276422487562645189633983477063864304,
1767778730868586013709847433631319260727575665539297360295411975280035996356572350442006429479599529239492186737194573335431212376768568124199629513912161737993519982650636712493751532817796623226457156962882173085258395325930415754727218132961308948476790238985493856529857267531471607916543437858402521201047976397727107436507845707056063160050445498670288716315214320011116683507332515108463342889069103192211540830211287144104306380981486895234562898531312978518488064185739515952634612850787224577015649162492955772130329718494792840311368536553486620993449390987692415498231152534856028265966897351648960928338339133804081462934316065,
6945758777114452467257492503134361234521017919061966456318288470456729381766306794787190817401346081910650848635849334607002120484420675601245718326626277955755900433207910490293660484466108615999789075937863314759802825407597454719201912546462144061721662643729415535769703673354418787930846257108637606652039397957136670396241117784757515420817209344404995388250421444496892130469961193422080922853676827383253991085309877292121854471338365620753551932323339358990435118328627022132801613488349351089452477134624803407752600735780784717705692219750132684890876653545759668750113057938574511059954931054329231006359616785446582037750162038691856,
40971238729073307951764063093988460988241560139726657978420090579705620860191715751778901522138711768682045159555161798836750348337637792923876132328385359902384197761584983001626958131362435106504170642263219098998650295508062237664898048326440588283983016339282012553941395037020795954004384448938459086015663096326109263280691895151462834963698554316316162074011367440824032923202001067168715529877977626249489745481568839665421601777613950960027729428500872101241116868482961894218143883971274026847735159460214541897365958114905449004511476606521128515340467720485502365897057031545393948573166316680591272845104409569833146444140528
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked85 : HonakerBatch.checks 850 codes85 = true := by
  decide +kernel

def codes86 : List ℕ := [
662535836355341170276183118161149399752464512769959884489992300413623397629080866713402322716690868827474813540761819845358677947843546924574037851903605953732429890222154728448451591009601694649712771322400997104940765875010951646292677065994079078562746858973101583421187737429942355464348637081268647994500880734308341942453227604387172259914110690839870091366843705923511274496808635627696234881415269157629986366704601786771148033927294685710524720275318459243075007538237172392821558777867060963764627110906358144245918958146223449961041896629303641212177190582493533640625771580066015769173301533707006953679341823956301028412795949608807244833,
10823438774921696174343275931334023161825064718188924899338605420312269944760109117731475310600584994661027316904777093175766210772473329274392290522136723802040590565998323162450659191896970545667467551287082323767056263526176450312380203328645761345766907259736301368151786481676186979679032052276742544489418549729958009278832102080567681756876745182110817595622207214103102045151062557673402419977651436323713428673747975487865015257390645751720382260530851591599551760351379644215877152966118404748478856543723890182708735627561421996632665397650079812078810679398872142178267806383282555586674667195530820212339777869469167671278896038853581182992,
137972214933529673804742275990223286551594547890734117467173121935854255528652790092894586226184545946026433928130548328225674980523172550197872044328747777528384370551880896119029499392810406619417787360825577177436356068145204502690074562014190547391883921131868605306614726447794920824233708362231354455755661134196306513845552341315996411387819824252677435825898579601211646119217299257894154678525306317428555682921140074443688521979098215500395835159301563636965649611954270505090706517619139997278971210625715799577606835029414749893527401432904366565109688227712528504684841284002895578448574055303443521830893978625804918771551175265210352,
6031461383122316109646338447204641855720567720195639999339162553251798921290124108016600217001639025082410022734395778966811243802253852329673491468089688278808352624396567477259200645647120371196766963113869255211639600376454309804223634736666471812111828115155850169627665647143892427632850533943486613270716131818898917452229599384255501673656255018891504814709413657306845027217968858419341637950788961491704031800097583688167205623897903564421171193106134606347569487908926848227920065865768431712303749684389718910258970908936727897535724204659725956364775254215738605062730444429471100363971701680116649764352351901650702507292876864,
2363468584056157195657292103676781867005017027241935517173979024256593204558615957889461812332939301015580693230365275343684481434918596742031050458216495451745376521318746396420191275119416497652613380864003485212028903607986609618757467313989077157758549713364710996837734022347261418895886010079275086971919943772647233017861315915033583735189473900032703084994288672114547251886724295137643362561811949657616221976075354724138585064815593396189925427699319787036980913624719070684085107464124309581023742071546650505984137070072283214117729431204225677964017642215113014766022897196463260785526541957208462671356217226652393354732570341580016819497886753,
734030772461971193509413037394118829559940408925330476677376992995876418286272659642936767874776011743470849347129837092983951162727159227149559598690444050351096733896953823228898778874675764016306922336328355407086169871835943139459297287454117662828352894170609448488233367260195705582920507423929659536532559809823627310782468816235725394671395708302936251138174872871370693952446910461819942161594842625998688530743599130987825547164852538070382521938721447676916059837170771345214325202542426582293321371063684871893880883617800991505689239195024999229761210232885020512172724060472735462697062191246741266388164743683902474029661347106800,
249680408141767226887712167583329448170094472991080485457546406271626042292704145019340909998392512758206442966883697648797843107004559163874412041264703829868858097087513939194035159757674378283733150889251649238885840587942803185824981575384827122672918485814514139859185134334326785414555575451712064932130275902099059715213188690791809958090302082895808937787864147083639302067076162284571170618254241989009019269726082387977269621676687770353784308512174766723336070535401793243469093703143362013494623382728400681618197509612961415211621454716548938110822140537979884773881829022642430039195863281813926210098539544835185931472088479122972736,
6727314874993837415508199845502250496989530442282427168021162286125240333132002903121487581924943977014361322776636422620708021474111614830339222130483965450031205499684936618549048863624997394204434620063151919022394290981154769480650862742522916055352596245308448706623502029844564458840649248282525199152571745091484869570738975908847808412757291189546312764891810326551207254652534306266216657076996795608702750718361253091408910824993976688282684910294478448308703752491630517349868574351418883752917264456055661036738949457887224461666993549162011626305453649100314761421081975427149031530775193445072117003345654572467633868200881905978391659380601807905,
21815763681529571324166504999141456182145215510162788284098932965179961355505308871704549000932028210478758114575833243906228836215465391449109012054734294616350941319153418930168304477194612283121954038030277107573829564453484802227221240611011997123465862081386639232284768154245607964737439221396151164263954291252410153657892454341307406394938228722600786265992977295034545414602907695912727460696074922429379192395577764544797241600037045970186014853260515150110979652749786862842085315304060190081756740115365451527680103389659150628272982423979744123989071864846871762059277533746926644789101505547244911530593352089345369731021897160371569033203696,
24913776903630213106979483044711063327769289257908862592200038707298544140091566435349003619312426439795339689834941048270907915157509700130480736683752994843503504466970599852485658894319469319567518741048393704987978317945943820444885434947042123811823357491856952798684237442752333215318619510546165571759026142141132390361613593066981617482439208356520487710688409485846138858205464603408024924688883154161646915573231764456834311572389680416426628460979146810244495265542009248812512655646334552855148986038333310033702137067710927669081140700584546749431837088180911361017411042879979803996795308898018118940061037754827357014734217820641787620959265
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked86 : HonakerBatch.checks 860 codes86 = true := by
  decide +kernel

def codes87 : List ℕ := [
10853626337650931954806192970283008181293098031005793746166408557890674332894693412623830809958055278638426165856673162778546474618344168501769620911778283515713512353005190985663627239031505691818605207866668303371271921171104951344531909825109654515016372883420988849019135009454364362560216693089268995709153925046905612949639746889596534279158418705277366569128026738778254505923642382206705336526895622342033974842863823985445853477884054824541617223064938106057552353383430027229711070111837434403439339875895961194157250718047608726122709663794562296913241993375845385848514360001110097589024307107576159971089807151401805381171910017121476960819216,
269497694431292874372700585976292973044942227079966744349147480659555191747241193695098739918149138697020345530465642794868139397770850218325754317149143559608034048477684731176566035971104693487406536756492784883701644514613999328014658594413859708880466945263727427954643985466723422933210769981879898052114007002109529418090450906779043158270905420160846911704653402341558690451452335015237293665370975902131922124196160171404680544400790316560549569412146530813901714334059365875924364172323243749437292337634265254527694305002789259165343390816503091916358431703645094414262872608589888147946633953672853227133206249837217706678734059196400,
90968835602803966636027279697928909668704161558134886387117243851403530773660919335873372638325331480861204783890795611138276799621082152757630051947221570193959943043771110416071994040683502951413882654402696734080942071307636128769854048351782344129210239431657216519360514847332440135291930289294970625565398737557376846747862167272669645928733820796518391703270076160691527163885364088430671182608339310809991215029520766802479308948760419750495989998014389563460240587545062969214138318847964240640274700076598982397381683527700466676205991609179835200194449577973934363783492034781605540215055140494509258124868871322781362438844068705791640213953520673,
2066295733871182203967673086307929549515321521201932915907928594238818987591600186352444635253612206414316952654450390385620336250324970859234285716563487428162581125129972969635835396552043086983638635899041795547303679790070958977840000577270321684120139937074261810230051457525465282511988034201782091004696475797295226485100142338870827970052151121044764892407240910074586156004655805675682449095266184481989908462117461534692448998188911180202368179033223553749860867526121004076017678233370497624678923121165963959756576757136683153932501705003699764806095149148037066387773940203803104936299665201641817252847524471957293929145163726059567528542694713740728336,
49346585219763886844395707022897136007588209728532898159542676889096974924291435159874130579206624164259903891644820372526464361315752692936787384717099924672642814535024862361471382532220620558150328431591902951163647587913067010240036151217455390985977215644999058513813565534315387478430584033964214332539731289055743982495874409221076492814449777181924646713063041721257643191936152485554817577861458925818464934028861093629013503296150190031437098406050951441740412502545023270643927438511800043901356041704544053015299795809452800013819895053469256146961175063283169850427089612719158721698427350543615799015320155517157183763497407908799318513820407527617056752,
59533485573073952918237984859859261341263074708029981200782468858188552982545053556323430667582960685407191437179472002443175794510281063894201627890364183268987085655694477641818695882899065011526906433870773015050368681131802242637289006147315936930968606442044105218023565748875211150423479502305010188270149593863223378855688983767250313904490510780850586147649567055490633032506748192754802418111979123040582096191278845035224818812966016630740573661111119113380722219126425980396087371719811478444178814178000134859970018411946005702703791859352818102808019658289248405965936389167918604131521562896054314897544458905513947574638003691009958382369122691964992,
52743049359690517925417248823320284306587900936268751324035075247134945920257689172015862099905316606266585147365550774974422957273500074720862180799042661892296798412261536836532746281561701781304351138602254508032943035063957581980365471645782865105730611265232741531539014069922499236690396588369172007931758473542587416979031705415511279970902515199263070041783148019219354175681693286747097405508728915992477446480505677507365338711470713288259925869775514204033232381581778320548111656669205709836013687485253335790120440415912121210785359183536495685652058019679290325562461367754363153035241427064484146979800060895270837648447005699269421719946814497,
14208851444555218071839227917670455809842509785257242753115974024817131041909476722491671867274979694267699752181384391516814448393283748457482734285565955109144743617549498982405592733492946591420870288961960806593747123166032159093100446185403216836929774059827607643562199539724741936125980779089356567579751672183241401428109371577434829927418234269417420714500623713538766366227106658167494449872798086288828818124570872877808150704037590741200995582824743965591953537752574533347995344166822612385187961622094605967315606750000749180176267615085135277031062196772378797328258504555847023322036390839142398601238216624204335916313689636034652033852336230384,
1405912255555783560600572063324931496850446263591869494784660967694881518275751628478185316791349767575751280514925938397472531784687731749157210400949335825764339983576808594881706146909725269448149430334630482443225187997268429725058235212323191493548166980812718869296022162321384233278731554783010898745948048984623556273326061278393488533529654451683931254732335069756734999978370984169002288580554717961448999754479792037586837418072598689162945514800204698396285992864530773345501535492534190074493541985302590692494650819372594950584080289802663721566522057724501987770446564501798486598521465964896756803093469666212761755158871392420010271563840,
600610619441686636405726254235647076483096804343598498314241920704816700373232050117265022722461904050179647597987571377300585753130694788394028057393956898117096203803803061526014266449944148385109212888365559126756444448242382974351598990709797215590681696210339935843766899838027236812201822482482573916089270081095697096509149698694065849982862291709167362865384819441576563341258829465046758661889315869070088689041965491744775125550224436906026127248843473071141768955178336851554019172886812201796682781491517082394907000545377802851198969331504163109286226447521549535587544155874193499256570483650612964986172835592218458041057952896905998149077543381364157473825
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked87 : HonakerBatch.checks 870 codes87 = true := by
  decide +kernel

def codes88 : List ℕ := [
129150924326121164583682170200860056235823593333348860768468499974307701412493619769673723101782851695838881862413098364577775215887296233911146396724132655561324878454171410244943830613130639127514475360186732347678775949592748930664000149413581228843544475348446414159694401548258006916902168748792840082035926296306506247940599295190465275325353376246856314942921183878091895997809136777013490736039575935698922685753219352033575860839644203672486156684760257119661436236734314160911282824576169458296806162359053002258432491338070165864844393994832957727450020368352975592832006179447732011268672218254831585500805677177667562114980306816030850080102666224,
26273600245061340226359846883006679074188643658025499264734756814740855528822118551281889484671382315336276391461935095101601077630694229429606750533318490647417571319371407117125519368182509654766605979374668160867450132750259410652816313247191913333096611638571732898179838395978810347643940327273683485495947774554903351995926596624782970257946364731392062040905382450922956482965108662470465298815999709963930017245819316389798561945932371200903541897207877296862286364064068206611558511438366889413104170017662583021477338654070721618795933208483447968248552487349278540328060218202966854416653282494090340660912618798636081382913703650837263236158984365089,
501147341548696529435733672155868328386772294165663749502224730475275078437036993506123610491494479071066613510438497253713373865336821528371690852397009097224435154128745329595208741775863479801452865325187698336296538728878319933626885792287077162148006082471914854082721342462721873638943754902788690686779381760708486532239432032095225586916555734567595138000382797431765184850458710710908533198479892606354001114221559304481014927656965781629733065597269216877286464413968979159768640397461396263329244103571205045929359547792487361016343338249058634967258699442479324408074549735858386855793286869167976407948136792898133323316602904229301837153810646013968,
2958091415538193419313748919839563346535779893333332500224254729381661238484345585524284762259870494161670725613305779064114813790059991260488142716992490652821002808481764474634908165018114733233001603233692275078933804070441206100263629094853222425255256561381329193518967332010324152499594352738706010769145254166604222639083585378509731862252954028194217500317297847077860796917984526308420448073490061862272103033115605111743793054698453852732427011438264807446271983693000967374579307987082068435489958761261588806901560156143983965999381958619190730332521275179608061655178161523484751741154890804564132520347238731754692191924900905149236519444118028172644336,
3423217806376606709921582434668871541868141609288211251293978325452832136869296738428252922539656483536795060254795078410517937088309227372086326952320921972258785444153152473049709102573892554261936391322086954044816004496455613772174240262428634096700650727924588151234512953497737840943500853120784438968498516594328613428168246747612310692903945914613451598194792902028868618237368486692259458677649707979513929990369313185049558655874657951094520824831615854897161949699805862602010026710977717685570051209139381657870199648683680171374371724387955840024566434139457493743783357711990000836333166825418022636315952539834508988906757004858245101715729792748299297,
24365823208124615995328014802016665228560314656757853217915341833540602826996176988501011934448045506638100165108321515880119971263801556735821722990268522172338245924188301765062766099982829754721725213210046449470417003977431286250248263644923225691773247317378309469385234426488009323789071614975157643122580448325339522842233801628188586163780190054073614695199165745761242998595860587973568361714533792430078674740242195922068806813560321233238919221922982473163730191720521389031893974247433910634542024468900784877440796046099045144961992424521450431021412721575283458914432113459497000331581710615789966452732270175124436117723649016331161309762618716261640542224,
8018970864791189795672801195157188071860883979692270724163897461653667350166146021668566489250689968568396212910762712382859329578126799191706623951983556767749920777408414677454994705818686593524949235174619393280779201448591677945459251446523623173600964964141504683601621145773979839035519028408982514500052564032198225870839186108041762012955360149948436318901570204483634468801192762923531759593841395396236376500243868895243647638520617945726438058218068985305526475463934113100683716385253557588739823285377671810772772616587032154042347841579203474318745885897479195261434464238417948241486240067452985590988965810004808745648317550406841725341680,
9407155708430486653990559090304200835138788274137657046140112975237002821131064143475638064861512079476252146620445040701418375778963523022058137968247362830483249190473048284492174325728572259104925294986820609209187983196378111793899580111094663655467238381269557074458774815845407963073905196102907050418779724329105681341068034171855718988307286648648231610635832859065885173545122029631941112829225006952582722567411320369836462164279714012242074871834570617822895807418411155833515847854625943500327143613726945882793071179001443949728308480323614104871533338599669938317747817175843312180586733005836789652069933786254692055440348488126654169746388968347589533760,
89652253031791230995788612816975180649887038110560139936349756569843341712174182381927153166909949694753717162923044402838846376929500007886697774009426648204764049403155284294462109991199299611999146611064929795210843844163179956283207624173309776952153161310334854281555547053387985971023319471323532853730105728916268000824360670783248626609411763774701323932995839527262235056464425461796098675436612612254259930008358731183094253286026947191389215776196593637159646855538152735707794111722186571369288035022419018949449354640219923368428228339230433557657039376259525266856581293029026067841070210082959606482718419214557450788465637327239943556846384760061975276166137799713,
100635273509907411580590286645568661922890854158108111797889069396877905250406755870807788732123904897009983686229168060065852151444557850315216161125365272023453717907060427633269112536289274798357725182323495252704031908141093909774276791552656178787891170822104238833117065858921928943920412220107858073609873568383870784478191466870932207461580419602577485593650217374259905209141921616791141808596320536890918666765310363798948765979162653344319823349427578311853700352450007998816688489956035963479788217115655274064405965164827335146189426642203732366356378545346047126122940172475400773927444424669247830900101767105430995188792006927014255624543260656
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked88 : HonakerBatch.checks 880 codes88 = true := by
  decide +kernel

def codes89 : List ℕ := [
234588876406838216708510275341340820004111947943749260950595621906351388562434320847509805653279541158890093031296114769018451983204382107642623679904554223231171778054788261456765066519200040728709989230516310472105239363305612368322053868218434283461871707133794955216087780077765663499641217806121271065735798526012434099515593228695785907433601968737011072228256622287471035597153721555797387177401527414608723729971975457618103469862223887967613748934501338033315587756531104150892986738337948600593344022865570028024806720048105800542740768343557998811630613071698645615185394960547773233234132947132751747249797746673131294318386570416228402721807806397800512,
164703604176679519930644698889631165484000165816758685088261406367778673651931696469449325508412513982857183484497742050919874191776407176743412952829512606571549707177947094861585268304631788649578339202282940057443126008930550724376239938531736568468690842922938823544326491281239475538749408887288408215014499352535496368074986565321890459586809072080145555679776778132674172521132728495844172525941692218648117902913695624503494155267078917517383393994506378411297859811911775147760537432831865386670485433677502696898742574012989998365751120919741721773609568269102659209127108487676557665011584553977982464171012962180484876058408224684509725955782070318949409,
217973695210324374830978885714761136131205687783458185423032521889335002594076101580612690930227755378446208131375272052713394298799361660271573887168155638318807459993209312597136110093991920493694457627615575285845910551380953630533818256304211765871943416373878453757175497875999850699284470397245535933191869945994486241232956125091364652555985179832226481707507277237741407324838564804664888077891187023694561831570086562129362302749922776252159871024673858116071917063303385603981399782686711591413827049455007233515829362417010458036142124160379832238161133495955510396210039804992883439242293281653196256041931389789540528006445174616928523814645518320,
2008234596293436619202531155072323264070837639321734009026277192719604541891737287037107671156246538507428501915663045735899216651114357915315685228925455346241609994732068459338554564631799230403139192473646586892512600898548379368406647676333896783639319862374372236333699637826115581268325568312949215675865993826553500159895347701955899322521682683216522623458988895219145586943972197096468956086090809040439321596839896138687299031512413485904279010031056222004951681792310233444580404482366709496460562715043921502231096988690939039477527074402679908684653189067483702651924484496058661956443897603526316018524540052217666250934990563776845631302228990369515653214635107361,
1985172010437530938400501160173229500597972387628380015819073639172804651590795120182369514958313436273910329763308510173072670036178441037222065613466153129341663054465676369155013920817588016165340071188424004148610034863470347634078901074968882769362366265694457570754921310966831549185395723130814687578015092474989116758159918881897473079571264055941291080952145188244710769951500439879414242789037152792281645313722330143779205344986284239391016706941582366082624695748946352786450413383501067479847458791690439802079612912732287027638875315919130017534647518789802926565114646164857444126297534815714288611391581997012944735085476715596348779173833582802620316096528,
185400811702229830424576227812422914302836896499205388293024061628824553090331130186169513052160339958695055537961885963975688394979126364912727025619258152510517466737683568808040473139156949573150307920206735644017262742846874433571536827363672975175030974994693749822315673899825425898977835556526388022710022639923917043785775794154507807105182891226195220686437105554124931370183518265202952457498858511276738564347313105280146200125891188432771843274492920074359902759336373071244465177290977729620147122708568727591729099894332580702603396518958023237322070192726678997808538633336573443274157229645154621060568860842513865002327213800248685713166269884567972204528,
2774144536601509448264774234437898345488929875343716639453548479869557312200777208319993268472901027231676818889153786092382908136521368829321781442064468383915370454532415856299184338292927076332477061445189351150285648894557469111217052099490174158069345475021751535313453625136387824809277442115247804650680524068408512643976849994454494921625676588053614432362131927878711750291829209836244142640634486137713171231157042637077236439452533856642935530779822474437402604225070062915366251980577221614466318714615941392766164918882633252856918913171544891927564105075016882852694042236373054865136689522173823738905120812865405973932834131752184587578932016637873749155537251017761,
36695811336119204359622648014356533877132519144983511636786766839269795956165888778665495908503296777618457560016510716144111942148369834647897334963874202946260379137060028870157616922472722649323391020610834348262525310561971867579771286102147648831720189871689989742163133996257424440141093218621864237155314245993951474348117781053084056224911160117508645959282558268887422850900093725990025367749040026500660373953875829858294332493655318138150310776248521615955457953768500277462841198686931170302357153821005172178330803324688738825040341520326469283552259014118270831836093152310150919762163712524623503933991667056727094855232396256767009006221824589015147321360,
3893796724740128728496508862887126841563859596405219789238891846748538099635935532137267334632284783551628743081970713984004370280050208826791059979761347008862318827714184533538357483282186298850784181634892654315815498751690443305448405128982800466880952303511067060505645671196920068881466770084239719416545466808150938472753116141147159440243888546159592363650017817489124604608011555829808412324753007099128082767718162470486794256623554181945125928716271262919155677082491955328443009839210824706236698802450117888538915176272376478257636386814772469006370963580212039060650665576915637942487001386829616823916945794599084514938845514820632959230249167967478415871984,
129683176030937482105410613649324886187398286661846148094203322350315898692441135395093166620372508239978621590691683235825475570383989462992828819144342470915617105611540250424302375579934830515944339325008833699571675788885665900476121467018476993552146475054700718912222912058725453655190269676855216312659860652307067541435171290602789600447695968968343758463584871591477495389469727388296246811629568352302077950967572563768815017246861372865730174546187145012049265286280855101775269202509303653262430281016992287570399712302406010441773874093777084346794942511980056356760596879440770045446357285774875282962337967179662233235207006939167968209293415889174616918843456
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked89 : HonakerBatch.checks 890 codes89 = true := by
  decide +kernel

def codes90 : List ℕ := [
15791347387227841336377216736687080374294190602059909480929273406220854986502970559246843602648252980219878275373449449451913899224223415002321891933831984780168487199665344142972376728199045492515474919612655342436752712093915406271393329403167286042794734332503539078154940664548704872862105537591415872631103793331941496839034319298086597428491564885864865826538040338176284414445664735056825363151675605401850221296639912788419431351834899752407616634350475813967827511921067017905864236731033865331729000396473742303375589593399315334496677014471150943025233174511205488891315375782622632882282425406924120925455746102604803597885307732768121163069984385143679728538903585,
1917502574262539979599915813870801130688784874781340913261292754393263379662477760220396795362374515801853163745983424319375081551464842669590842717816415645751902479461226547827327741693080415888279209895909722265355317219737841229180657124981274774410138669284808161812905625654351036975824331595010405013921479390190290055671094267524196400619789021215975009501509161443292849217932074129003108157795550518722767527887816502586361338645375406766964602576233700307567175516028194558764137738187123304262411899202245720279653394507781688938126378553062119024161123543777468667019597863039152445783400475377601551338879853040764183670047496025711576167755727843583683710960,
51510715026099913687106526805242486704417160612408525517356170005431659394823973461379641498587590831969227379641419377532498681976364177922511425304567937756153157032147279118417215915667395367673148730726968061893285664010959631146432486611611846547809938881186719846759848819874472831850943493070686500932978903755829993964327495375277891255287475431218529199496172396523503854442468183491138305758269154332331576321913398911095286544135491941692481081293372624297041455819352551504564079790107504437459519158992800393806985776257668728865202007784165525618616089453456264146828868296207224602750773624717702424839219813894562438747859439300166208256886842927881822326612032,
806006639166030354439653227904799618458994078037489298570747344025848434992210321683393829815566463885824042326067638582218482288332249767768623925137371158616665097169515300590545989094871988926861136486260034924910234492410563950845125087571498540908582912687238960831507692205024600524886140306451487956318529286073791945317200013328722638525878942015582796729256128677092581199506191595666449464845220518297062715706545750979811542968285925684824361316519845554189225295396144427167571588949309404515950731358704982787611065062898512609270086476855755286175798913412295760198808711010146088522573541061264686639593947909207177696506515438206261020358790866948557529305821134289155153207518241,
1137201808444810216959650597376837584461046718704451000629063093627277494755383371697478261847066216870437980406859248923804007225714916023765408237825438228318960878243914623122200977868634525341627250510116574672255464116117418535160230875637399162695430736018123381545583203118077073242096142315798869404634133025247042916714235307470190506075988328848938814695393183888645789421033288189504755468658610991642159793507273729229618591939698818962617166613770274501781232963702520606656494394042264897853118369580655381732998689284910637373579738286924154241627608933967219002687379824088247979033894372379991850726384426227659763554002157409775900503688215902194521591792,
2306712646517752204405613194135831262632584446740663148946925997218549828321877683869950946819225948905226031729304635716281203001376401176346613519799493071526923099645037617435480341596097545082303858981637289840383148616263570165728232376319424581481704486707140815466272947534117482706539293827004396926593682578018219757600505392096079023389747584996591694681395079578681394736819346202697972136499840686621679782709214404356121364632108881732307050303655289913504027396714721096100297013166526447567230529350150293452371241838886043433598991712233903336260887978706967590866518889699162440648346567347961468101793526060572152022902031493032160696769291237235536660755921314849,
27533710365750860133115614625717960576035967230080155032728173968975951838083353403923180160500938716160371117496554761647276940579159487544145961624346174939015935129201918110351324389338466213975637630405515294090269326656941043867288819612160961520415626907923135490574617810387752503275749941346404207806060587338706640245851630123366396853761205132694914293349801668137597538068517398359182888270404683279555936035997363118491915518151405393591496543984107619469143793685433222965465835947804369842650482434155141225894575397211880628277417684198658431007417444243221054895867288755619642976429664882705842936991297227062561995731108144926687129663000531861328598704431693740858571017162823696,
71346365356976149970671480128454148907468547566298200985784800196452407797040522122816108908828846581984887830605924308707734229099316024418337220671429217568285005407079548777829294186842785324047515669380677450174210583031779657099532040284457583260731071229809435902795386715923241220402485298724081714449882147947361096096366598677522541475761172984503563008994937773590147513464199486163467897878196977383823227271259202453417391917446858925511367021885255861064725476342233700679858750832566266697431186892951890101701839457837894586125449796259417352053901766532125847035053882441142033268676138040412196394167929276368950182378057714340348708304384188027595355961275961328,
625046866883948274015435954852666076396161272588765486567692421372441656738450112116624230394497445021120589822530437775560678917756499315187792688975704896837519147362436473603787219265986598602746592386919154477998808894416152907553487328956160137725607257115553312428145689034580279349567606686942922194693394906789122963860955385255537304063207548679188752461681868908062614936699285640879174009274531648079109425617383639353363029010970790670450458498582168770680700866578252695226936526851639048462258964175541848055431867933244515097229876222709529659186506311406224428220987256177381851780589926669021938657283792086464467603654626830848869906651046843932307960154301678036001,
25780048099718847634235579038171885306945914787913288125448017785355988134696581472233639069028606906792912143274157853590605221812376384771291917991811460836237193624963171579952095855126903413085622214712144535070138070847732991661488830026173777222249925661703517887738605863963050804569811334153355022803822926716257667643061012517340244548557290748537284478370916824681424893302759557025143455164991276284567880155212825910325092931786673501326768382793525841533353355560216611416902467231927805149582357636713789742148004503947816776376423280409118887500100363899854043539832634751758013934653330648368173216250079636454732114270263261559650528246361169031512002542088689868391553040
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked90 : HonakerBatch.checks 900 codes90 = true := by
  decide +kernel

def codes91 : List ℕ := [
38304072574998417548155133604738053108601014529825596287908301619257966980363894282581472622482961334738290413839590746877029893015554066622362790973719439742237128309291363208184421856839305697305415674962971116664392903668164282151663199214690527352855388595536205774707942482728537708572875158519250449403745245227654984193514769197904413677758724304883296325328452100416812243910757223159500066338065859047177166984203128664163794775676065164834984902375783058752986269744827176953915806453312206428006690657311255203553487423325574225937129313682283631619044029600428227636875841219681028562091055478778242603655919563750024840813247868212450646597843224323894022250335149244218855408,
1219903963611988538406622126050656112011075026192805138036266872978911322229624364049105614949593614304298613429403643596512938151311359676107026707865948892492434503108350279530247158679516734204864991573579478704462419049241074469792491872371928137382049462189260869746612273222989642443780389296635720967318883859564568863308819986348268750834258365006709677478802564810996080755544546383404832747309767971627338933795171766386035829705969405861091102912989739476275847866709478481113099109332027130851463825946520381581714499863395062504077339706725451547979313349745452298111605729309150214710305355561919510278020530607033477788556125949128643768704125399004371585322310033472,
1101187921351158135417814978112445897214881719611846786122707698276414456350970125888877785991135874274027315348966064459897669598314988655634263427291603198252769187520027531526218640729515623051811438244962954979206755931598779979177655017867504484645612425989288819919928811304620571238337582116419373391371285416944529223795281775622875128488483950739935492298988016060953056876642258398280771573944365404557972816943722935497281071053904279835845974885887359240165241725088905586979832053353166642537394398457943107781423903800291295854884634057535496239564553661396251554947784926924603501433390616711140114192250060143346111910398284176068232184332706701841320252539752894093616161,
4277538212245708112453693031971722413004399681745464890498587667252139034784903362871797617583903874711932277893453063883092863749818671998698772998218778643779980972581203581537724915889557560570387868055037421094085307707010511492038246003615889463811809511525215943081240365286450270950232532013086481296687661253374752089793765660177853018315403263559614054847776581526196840648601810119334122467245028072621455281252534820391772445709444725128702118091033405617518806840875812829146653006799935588278560408396515973012287591537674771543281466962316384000258130567932632789974878442638310025753476150259315619811512940632154718606523726846026552071545841970881917433846341101090600112112,
1176008646677318575687198068113117341699728153115435823942407758664315145086941288393303050713743812862705658303013654971200836096578200645698515070958842883078374863754075882954334170671764964630975655297370891484975181898803663942748226827242504351127398647595586266046118425481238280518621582124452947391600684268640127665751407174153523136756580933388676230509790399874466540390432645212236765202594078481160313369742565194959178136434245747069205947978175286862794047995373359568004269054932423338682811428997033945737749898878234517243711308063567950196284781995459950887104967571259900460974590102733536391483951964404687528143759481120068813797062996400422166387348153637855771019670315072,
61493053442847662347712253780759946159277059664618286239227859677504467272614211258570615761699082914892185860029575710850096177214857630736955923386229103102398199508420681338248514483648120761906680429952742440983753019558768489967175798544628371160242664945319160208030056552158756716875773245159421774857599463422834096793899779102176479157189368257016935977973977142554866353717046251814857607461422508896705029644828839386803729074913152039110482421771939376895586027120018676668481464179300420015686452419600496828369921263693949903053833162556347610105167214537428814162925648783516460851570432874961127289219274114218215113260545034089254069323455126036059423132809716769,
62491093802143737590870647497462157131203748508001455034024066292066352864279111596485124740872784240553332866566992871617966439048352518117534658597055397647450347197409510556073171458169623910348544057194692727431427547726356941567610100618111541437507975491869308983374549683368820354276462330755802097153611875901065193168334735870963652560894103103128997552588461949829547041798385630714414543094970358365818117359204993724405415377987547834853769054113912509122761185951302761960909209718342309313402521871141793076544251297428181542394489726448809344934902217480052266529190079774491359201722414866426765579831215112476001763469523536446172156829820692502815358046192,
5615292944456055104750591743504219860706511910937023893407030050848449653695027660598427874159222043208354926830256795935946287665336428043553433740182927288862922651802142711890399363013781386880835610935278877188294025235170474027014439315013758274655453108464676791344122919127728372802015955425904798145447239298489922941298805024246125192972520099344369820946916427817317622184597247163552080402699668359686461153978410881448757054183499497026530022710047264856946434714175784383222408401019864239053200902940042346062443333497926830306452771522543290244276798563346237363778121607403958211299565891695934080895161646199460504361158973923353225013168576388020435085346187973955493635105,
9810711870755577703774463475366282491652242515278783936027031534343494385332067906314679640245906755314135527941874263555291496702363873546308988072768735330865831952583190286642357529495659017251302757994503857050998715027386510311979737916049925436481139625739804453660128269037243901404245456141691977698247772379437147927448499814517443877461362173952082825268909146282378309466521344322825813786764665268751309569836570514556830848452100875294917326576571394214900451709732185622713630242575339108276819210265803895077203566737054983004682100116939140570375748997702473887997583377880745035966752056901481531121097028934845810382284495223809213066977300438278538319936063572490530806798352,
665712382650525433511677242689444190560174042533218210090903160883170797782646680958404121021863785525186633549577676016995550139427507667938069581860794099209362524912574305901226183592781542539047372595392163957892208570181953788939915251230331028021146938273304306342263515235717752450778624281558773302972111530391478108754205406941738650451225827743746860761576672578507729168415810871598152047395025452154612051468613592417382570677395668199997033581516491881766081214445738116632348738538598401168286033188657497662433957163896826021660984572216941528814875742596115504854922394718226359608429805558963026561343969225045570311470646355774377456878371763970340614736942363511785531300300415835295728
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked91 : HonakerBatch.checks 910 codes91 = true := by
  decide +kernel

def codes92 : List ℕ := [
13732660065658966794587496932552974834089840656384433345125963442741185768085519292325043701651123845974011129688325179992236855737769724020702002418067714531710703094248164244348284099620566454225914915980146751651050237014406801039555216169451292275848492065110999425530537095235218298713370070437692443543822713399683817611413385491233538297497144193572660443330359700383761897132226346761522941235342707806250665622163155160220756240514235715784570298948367606745864222902408127738042512570183292824155374696924781720011132644196749808157353441515950114770075525353540788911593764491596095682413778986555979843655124997668595927101330320539404824221595716759984102315714908118015586789615920916538401,
2902491907524824245116525983090259679318533447888186063339064919000414168950791050766751598777405648146804255311538926770350189208245174863473425538340115641741416517838246328424522780894601459977807191802491377127092842514624052119226500676388547365196952795580940099379553517945779043145028436458117842144237201837699512108921103572099700433085892655166336639872558959718325680405122043641366851531472144605302332098290964116246772015687915777531936364865071978571719922086634141647965493182621974314258885689977865509373997552884154847038813601289408733441191756386709824169338418663928288726109745624327724340179572091847268234704997806750819673710259121692932029202001515167771017894422353936,
42616204422271296968623863175679047150800108130602078178982361391976868835154080379838380606029413896450038033291443862086707893139527053154006964463762925002307751457886961277781271702738901986531464582108808543868406902175534764498788760483677201369257558779439101752233193022717175506381716583671206373444110848462460810901245513263638373352433514992223562379568415638365675435103253206772553655878350841650545994118261386257044386219613184694687122979377630066988954998519337369973360132922256260273620098682249117308818315095934895920100287905236877906936724630464943477049367249651613717201247798876408327390853893115424330439298518605459960828462368489559508931560189966040132826394582670815915921392,
693803812117632773377561281709951373078777453125074913365407703469129109321948304218560747894956347933080742071252164703062528145646061125790149331852332281028288767364808754298818851701129630302377409714799294418888140703217723573382953730101797059500612991279652098993408001393678937294771096962158289670774187604193366308795660807487014042646552687054346934676782519805639916772074741867662700613550020529794153757644541237805808490477075645574841029614101921404720770659013654583690310143360793517429490475722100330821165437905360551515158371357606800054100800506591952082858978346753030002996373550120039060743787504061368295725081970794683039930822661263948414381821749064753179336325587008,
469272583140865990666737577556365214497256065534939183237370296269161870772500070631679275238920508934725713470710255735225747295137268693180937078614583361849600328354185746113902074899490191479957198695604306647221553403388486248927273091985470040368944270798904128621865498401063220555969536642230793728190156365479004736902702103479269017194468937119938632815647956797812698898279704617226450525541482517358673789743500019216009705321179841766076982503255714265576642061997620717964769282537461724694393222559394824507177223947829650517418617561620622076643438577632557248547033646804694083278618230905874986281479668286633952908152041689320415501990905097605025986990945389337977908326351413208097,
183946132422230544043924470852457092736886403566407359046628321401132770947981526047205430905995497506624528107346598424213199881130709907796446192183048103434932417459222278364822804804734473928146949331049970711485785934977174836576550633243438513553633440780335624507869726411677571512223804911672241354443082015373926263119411601851772272937933633216948933933878454759657899485675074070434501474280246645144126209556328932026390925789575228192763473728567509415465009809358628155880104338426328581534351302082276013932225773403572724459134880134669829664415234884157198064918727173040533861897511572640522058311675354165068399359229290965802445482516285892035702250591106470795178910562635760,
111990506696727897909708171197514615009028943456380739359227914992029653114367768339911381344580170032493284482920932375770069353696113066182962823488263276180144965467184280087451561037562589058975415270185290460922492726129215384092330758152558147173344922150546108081374145778181222564991949145605927576499400106412504533436943186601574546765538583633761708098431448553449536247216326423548027876012633752535709842078209805434852748983807910564931640925726974705940104546284557958768884420211809645449829737459085846925462891871130818371519101638205754853864415450928982977711066138517587148352150852004798303431692417397643392966569967311202579442847211113402056076035142441050566167155564608,
58050350390184504337263437069471396472666527713065311307902572035745357912763667478280808213888796665667064868625331162303278618922667953479616889840391997264763796620353064174209275152844562446483192062775594825192393164070364913736689593103457009356832662308384754876380423248903078649348847613897489860099482207980346723692371671693348907291212159982738226492864104274623482507969820607573395842595167853575812828560799796690314465957272348470493487648357642513337739422953784163431399004451991209828271940681210209440499266149654670272768727143026540897839333775352706492300035956192380832088832352981458479425893835132728767336531717034730295067961263812483475546018390525394138474895901167504614433,
3756220789061261332263284953593285569666987234817889488825718607520009972339117422486169147804686605566114152486507149538662742348482817516146647248332493514180700707942443726787073433621852251731645746945815223381630477930954435274671696126600471260174303291833966182937259027431594758826545458641404233065902202120036468759360053708169149873038794768798952004791214929095291882529988820058575678715851946953764157334033347990653320755790353060755525806415406622027604305062112646786626477028886038469887704193905588311741224542792258777921767809895936789738976753934457078422198451895710945634953586116891065294883170254660944742018248440150664199311777069335378916718704316400,
12789298737271055076072211887536810332592395553947699713495993712373942276194081661714809693688698761380610419558095410628681990457802129456136770825221347629032506964504894241029406850560276810626078336538622909728226236809825819087219821262840240026647335699486391593913843974227015080144943653318809231939074379216466247126274452022906216204234878261810781503912229060312397240809408451948173484569309386968335412361279745954581496482376511412777993460130051715129002566604450845919829486198771783552965935508877882212072526124119998573610921383978419498518916328391835997995235853533831974787698055865635650878391425262316871668087213450627509775624585352662654075041991158305470319768296949620061036640615867425
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked92 : HonakerBatch.checks 920 codes92 = true := by
  decide +kernel

def codes93 : List ℕ := [
771615495759173293797392676204838017313319211964100887191958746581342382579444407723335551445854662597594229377540280572765243022498192137011555711102471808993399788666498660860454395086258085303430250558996539183212766149010895481002724897001248965920860178079452823307022508259155131653304039830088224029771199723839209499986457114340189035521155997603012627961507943161768608417992456070082512526415188095871852903870349386055115762708940304552183782373062619661036409502588927035047392534684483761008211719682099142419166256079343359030069107358323248727868869136315306143240550103442422246374486709315840479491047497562857322714559309440286339314275583086069869258180183350575598571796085440747536,
1269658206972743499632233452332269020337331041546776725738338775560948485582352751200732545635260812737900771344824362940616468198062712220864270899248572903913991540029907695127294998535386145696238587908124854482783518576171263017848521145171938776497046199667242726157166268659525749792709669502448651074431136304064561829145814579335768994081630955072292860206497483744765280692910068189480936066307839664499793595919995916654744501844512340508435182035299115016142825015224292793869900076813386455618294064101312082407146748426409773034801089596124138211908685549592298107290108142939372894965284815666243606190459684517920142500295894669136394108104579313263850359777113182725514129397370572784,
1503770394295111238521365060139802924385216607629527649973262494831547683907369557609559047722854293570714134491282214475704383368631351569666592612598957881285459059362324315433022254298984669947985192286905353996283183213865287285855606828714067966554112631874338924034041399535834101417944875426380257161186121571182304587123144684469615259646717357420052072769788670262841974790853729636650247055882291425478848882279614347265953767699035673935812858580513520410384711132894473380426530744167992572786228045379729572790141443060625892199672403879115996725220248922003481621774128917629235371569230119646843965955950633391660167508667873174440731161482878320359979159638792587967304641687557349725774881,
108068384737826151468737510786193025580287728433551819599746348704268617296894308171736407361020535526874837306525730093293715578465195857565062518381134360848257593014820865381087267480447241134701775582997780550730175568623147415067147242425015630981790449233904522908617725080496719468540089782982160058488251571315666599700164474051377176185522099495906593206710322078395928997879954370585887555236880941445555598084050750042381484701984189040227646395417297966084269076827788546387116599728630440868896852571978985286547957196667871968252463023135699728174952561591508082003589592004400601232578385304525864772712179681685813251875639694087859964691288651713575807161913648716502213302288,
56563207940504722404622126201693426610265587336613682803025893183628923824443893678100664310547624482794941421383400531389714300417498369415014300558874440792511669734184280043763852734943434379059740023043856071638990039872941824604539984115651221851711597399822869165228794308365128282910594819052322764523018086753006653528767722318999333824472782089301249004053717130157705843912959746038849957589848162517983670875402680979958995755654837186419809090279432752307449050404759160365913015342546374257619843802024063096590707139339376861990359091971240087250875313890003385512583643341136227612889315134444442596148031620457558982828292235928886876650108893189823961442566638567446810115925668727016255377392,
926796098162113828148896250442880369066936069356356528550634118016872775641719102574858920412104251639894658702342569902394871467593196859371673295817353294343049829827002285421754769255690900203532341327966263512762509179216061007338560549964191560549944508779215749706828810420411623718005073245175551500754302348603490773631060446104053087661705064326126560689976519050947206641566218636918021854051417287992854026047441274709675190918184491368931887146507382677948289113065668803849186750433826462517736609110719792375232417904119446811928090481808942449818162642160081464386382797394365944006920023629599650734596872192884104085343025458781966386824882132368033506402148295892436353086223264721568023860338752,
143953740115953272402276458323350424976943237983807856580698993193944944804812555641879944320177033755579326937996693651260703036486033126381185021441257575712201959444361779168142666475353483048439038289122451970726302387886956997088426968616834410307009734001666924179129564663263867686758347723454138189656565367734416646749504885640933279923676511605222722392347547041208911172679548075845278255203455825749676874914029442339869465527980904423273697645155896864459767339361106420921254334381337872305758425404747970062138642550626489084811879548804179520443943190776536784833056270610927555715697271643837382526470342684328651669830581496197536480742564901914585797148698705192108377007137,
7191227838981666027646909910655547668036560830804142176634635367925477491296849022954191000605215480178740585016605592999515279393887438197134380118505260324938254045186544335670580527287384362660880680052506967030583382595315512396883828254617406242497104551502054557562666541247437391475932530950902702777527101371203001977370833673727677255278577355566549561843831688978009200178965917447963003373755287762835656717965567509933379992194755239234510777794158989289977538876511931776635534936585624083624842990407381332596821342279771466289772318325985347992861524280549475483774004539618193274475264863998882147719137845492207323209824449680310221940796426963957305496584526113220317168,
402864522652624531272399277550291898286906710086477197546421790323921443319196665588439615549517127314169602613180365706824971768842066658045895444842718476174759306827658563366114592543518043515717801885963779046087577428462916434487543203164985666633875322143345384826398603245416825039224380569322336263260158350274903188553912244726110735614877319884886846156301549983256807712679092655972618883850395170106209038246747958915998449869819374990257878502965679348644040803629070962854632986412931215911606931487040221631237072145951216576277785603531903912352411309976153209198263951576737812591222405051028943275269264159115045501077984826151682300022230475552315221007602861971531613799259054003105423424,
316679095323145747876955378129906704119690077950061673462906771971020128534749294291388036896004999265636621142897973815081973675005626420192457286464388155707923520564270893438808308653777773795231501361097714133542758963307522797849069271389449129710057976209012037243819091963540226628534373579130944577687950986261229043767659135577821913142919134453529422782974409071216484337654297482233886988175303471590086203067775525353151318174848535425733647321378672762565544204716651283957783112317887758798223955218926298738188701566606896345710188722244821118793867572291943096186865827974846772489765711374524836628918401621356311942535845051324648992753378836798740380157525842869723650242434917581480993
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked93 : HonakerBatch.checks 930 codes93 = true := by
  decide +kernel

def codes94 : List ℕ := [
7238394222146743144290167716432264054861599681746815112992600861713832381782241860913977752307200161958334347567853008131667125362544300918498236040891380434431144469902139279228256412756394057171119781056506224499557234879486798178036632423957264420990107197183151589504083228721902174398323281282153101917745706862365607635449562128544440094663410967394353089075253278506965400898218513635207584681347228825777951143692291672178530372118690394632412225142109131190946741886383608053363208243827638962860313439266320666374974557206789136499798138245489636145591133133972970840966258551813973442800947509208419636165173811391578928495938923197595446163125784632579983685645632739879294930507143533325260942142048554992,
34844327750733985743331483402404374407278763906794438576246134568480573504569769279083498050603880580647310832275613816416444264144337927998228349470095287593223576404096939433695141076549036536980286852533210029523458925903732259549648943354366765954713335556291481433375624539803141045413639675238307202707831031897022781844425339491969640060438336815172958862598397065258578253884762577833702379708550924939691301420283168074980588965102886798592017152660698075160314355619325540520120306216487843364099281764371770421029299572899256454930178773194555541083444553021389601238331416508880062876423157574265894869115207170625414054058368265145910439166130334173628191665492223276706519087938362108907955233,
998714717901506545522518616736254451480415772480953083240343932188964569429811996577889330480185694108151449150572756901786463973254028702616589057715706552584009338371390502668599854321202403932020407199337816357864268782295661057071416918780635427150012675078470166540045756845990036942917998109982048250347076472863958614859442016907527901424379656787601284423439691287668188225726617275742176331852000762424696792431134937169825128526267602024570804602145021559816153812177254263469852067007966646213954164391370751292303838821240330288971777557189451449713488290314571765169535893836616709371393824827907404222029968918622290302784998919966673950214607741310294816607240506111772505217345493008,
24719898840263264786002232226069923249522865338152804107673536923228696871399869007588760383888590141192375524863399833420566142344061789391448377879329960176619677501069101040578077178284118853474493604415574518000629678439179378997299417537471399216475401675032334630313363835859931729450969825106651271682474423791634874257782034344655188572104272932234631280678655724764608873443977473104933995896702363441974921345036508507025649314314316430837295997360743768816272219345775298016048713401637031855207723499769598497085908787234272852500224540045002219699992088466471703052706719627596854601089777674644781049046533487522937858355675362052137808525733112479755088053922433283175463964078341377730881640557578276848,
103825398198545749545988080677453254740004370264734265352089152522896553868087632190866164590483875530159374065278301055659373163485975803652276931625996914891491980496186825482717860514862142151968165357151229845857769658917010141597845436492661626627184746421417056995206667347444841862274030979695338669555889287292014804030612417278232311398157890470158326059636705213962105739718158953925148104202929693407893988256999951971910974503481632924913544010717914476941399299012263338850378910327969832241303846456646609693208172661384564592137807419799735012679284376865611023001521699904994183372580733462303064752370275560941889613633340574387773479611533901393131427907401471397610577507260709056638965775635190981665,
27148718386241048157354352281955015669909344140477627143251784385612544371720074812931274028933648417886844529977677641330921655509304212348834065213002805191160178599078361572473831552751043530437575784105730631284223201780079422825275674002419791793354526229169078424935466838015803745831809960999869850718065912274825185802019629051722052788204745464730358239410522019297828065002059105323523604932845807352361844289800485790398632953111094827956095278043196016458278457882050121467508517257035610409613891912773387654204246227648683963282027048758418716435727082396493914000469489344733888155388824006741357541613871569225166566112105253741845992379248230306800077018093340980578140563342678382966992069424289808,
10778842703106765189467255237059776652763359706367918712426802596465886171823947055827017856506038720568166283487537285544082876248960148522727512600894338256690876715225772983081886923477704304435632067713094920412602538567301909269922110004490305146145929960192748445527795059267670197386692319032927147405185044106692316736063031280782644468224179961600304953063635136768654208441915065043329377810636323740259080359824945759772139363975130236213424675699153549379877183935374816116179964623466728470885739643116124382534396439784601163441100950959513578498105021316638251620782209891490500984048505206131057259001171538527924168747878788959697786503768382337664364054554659700973679243737846260151538929648,
722151799101191937920373534840180238942974741804154470316234461627166374939369847297062574332277331739090315552339298510234042082113248021907967410838209718084684706085623447934944908718156942742894906925224571165184149273723924462224262779836088185483555353327909617337908218840750112941267549339643441632337533107901692963637423515136299921105319515807981968333634019840350395297051714850192593793266436673910788754412214881498457414370344171048231749219589618060568867985636180645019649598407248551746689711567155340290073852386657696306027941795659793473271192420073816764804220062818053982076520563264649324099971770132306659560866147996938539404395912698320929048279545074397709653689505991648658144818792830430994496,
3095781458162325294672623717303913005971667461571832208082416440816440518020936832595196583273980008329105293396516962394492494155669455171484588353839594393306796265383185949577880017942311085404056591306499489611347251925538812386829232791752033705007344340252123404340992700456879263049655089433052534661832359859049992180617146325434526015245861996386790650987281395797708893544986083868150119217901458236093839871534430412509117400432007090992098599339731394899150789804313117464271478659953050169153594024240438333066908840742069498295469171859572322842603344964282104494994342427918912445467574247105739181497191586969614201265350665995107903401513711659140106540562924868559736135620134771497699350612027663393,
80837132373805948241501772399273349927906861358749386343374883449902793103466400270224232963453975742099039425529288827906225037962757310700033876688536072538812553033679907443606550373321890882551492163406349664692529658594158319628317492556215596271406090779030474218985931177450145678780391123782800470257977212061480907149899445631689570606868254288272237648921539253083638909884052153440223138045768149841109348361276827074082806737142181144576396922598414293923830851637518790959507658237654805863047961424692232949598880476557927573023707350181919767877210527041536244893721825625418751178019966800902544339327858557134218806578465660156540517108337323177675911943630972355840340095047562200113522988529207547590367635296240
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked94 : HonakerBatch.checks 940 codes94 = true := by
  decide +kernel

def codes95 : List ℕ := [
863314810213837596757141152897082966872031867571381696293149658145424998192727522994258404842804934767202056351532613704921431766337179909217584708112244088285252640952148599012229758130962168753056378613303433665631861398772405802252852118497378421170694078241655768890796165782659349543086829662270538675775910093143854864457563233429124041652015726362163603644923103442149432120048873104605780553102261307212253495796583912929684271604452077706464911387681460091555005958440160969209280092554927753405842867939122680488640957643830503322192584616320765302568973844676644105892873440115706339968198955204222293349489911904377513390611501522929282415209404365939110184070684637600829656688261557739184192,
77879749792196035179451522946272095718211316414308636682988161262725927301775136337247611571761160385571044030262436004376704732541741528273919625235172317600128835360796377265299412289467268433787565797925584420235875812103350208325718671103648126723105002444147352150662165935496651206327315161314263294343381901650281439702884018074539225980234293735955483847431364600378978142830378500892440358744550171617110579615213475740944904570982433677460103430040073000126253774417325268071813999716221051275761785431598222836751094282367860962741490355280472220329387470590782070807115092883040422859969677366070081498560012634781786144896020008300095748917679322799742604814494388169294704691383329103846351475113932344132658209,
78080307485402686315759118767242106077492875474148601398652018914874355901611655513182181615921112784924213577278638545086760652855827029703890814783379128139103847345972019394677030597977261210165102104049580279785257255900721021446926614516703007392188024878811771489931635319974132747897587093642385591561914548339042767368456937995895657994933388115606066058088919954174664418477851784424300432625721399917759783146101189636453176099073448274349821726957181177361018667004159076382035641145727698383292842331683194093319959796274141704956695722078818955227324261312664617240824365694703674366846515891701926431230446358531055025095396361325881203231606934665711019010781036487598227119043683294613903233008,
839891661885478979782287008532600183828203343907691096701427885312619492491277473902165890329391469977433870191008119788735007008753657211516360868466282840513187698041062939487981410129463777628665618952275199015227485052138995753076686815587915162166828686785466719488049157669528085589325153433929884374686200423189518214245073282535261947522959548254334248058761973440749568135495505441803487797920647088028060023866729495174450859552272373515511098375964496560613274277497519000271939420029185517712740594861346021422077251242636901439946850392261389130521624682156087149832315251702248124436307990179499298099503016069084235124620158377335772901345610865324280029369603537063636718740839706525190261284348961,
21846218100297643961121629408444003608875485446649475200901049375672054594571586464026741539513079990928832868505324930404694638528850578755936166215973349164411965255083956005000585398878594401990409963866401311686428896696917468557493880508909300302310757270155006577458936966670255054202657883338804074147029583551056037239585470287420584892593507730949987519175700733743690104697056828293072819427164582838909353710008740814793585768688878225292085274477350860605798205327668723550533028303099629592413125348369366571221373138579843820657109592520005356783776514698572343783838505369702293474434035876039394798275360188876794127826336070404202924187521940951974162727938404450769321611199072083875856,
370468274292269714790950493750146626707444077172564678791868310363680921492608880388211272328537587840743315258357455825320724803877916067394276859623802664626992326288955444446920406407491470744679950782431722581322349006668812872759317111031223749418977979614661317805026786931507764490100465008251163123058685190297789863761569682740152258906347647493788894016795052000436551930779588403753350035969182743417795772175078465603520018584461087487813453462021575041814554205046362263245700886144439002347717027839606307092132833123077259294343790220732137606785503885644536142673324052100968343156650894685822744330718973158683034029025663686919182739310140993017267215809115326018275531142384376427751567331938288,
110655465000039742810886798250794481544858051807569766453217521261912687687394349315211138946041815344525067404702865950035333043377725734171533782545733866539556812791048389845419253237094519906390278564120435878737324992517432452726954705575464718897971484117167392545586454594334050444492218309556217016962755329307081867795502438197896936948453717008974121056075833842722481317464168455709407243553901340096656670103682727171193250829838276018410335629610934730724435549392878827029985268827211924449519657694437934880659586946013889864954441764604123836847754908244506342984866971819931924575733908809944813744856909038987772891994171716824678712308990173409732415848350896268309090075582018098095705834633604178977,
1546430741644500508101646538939709859532075783745952729659039827669630019392498971478426617547687566375290910842324261828818497072358305919689996440714520322239672700147312759662514641524926449543957165285569108819429497519813333845561416366423331491217205648967402509261945696787511046551150930635428029203896450753823601715195356069570590226950295492590694126361578589256079628953484627083766537735463161998969508655739250368184482194235004302375349584095104190805323679197452281827790243907119549144310889311386813929360855063247022722971838576574753759480218185725691844859736149005012705864083274862928898893818280073905566426313259939142507922502932503524893274394808271536053992309488096714427311975274512,
11567068736785863185475367833251352322519048987987525830504381086850471089326216975491561438983659707190418535077572381624101137406790907711984458759299637087615459258004050713429168202645083496653633502750146395139361349674285083716989400235046013341818082278577075819658835793856924985748826330318095523026459633737962350001407113331788250042508395164824983828006927564505062622285830073575016258100854884241129117654834784121204005946224906908331829004444096167309047134931536720035458261551797025331069616074711707138846012941259076430062482578083047181484373218123495428508492919870476422510726983279689704445128106594003316927773159036989024232554441541011141077258122005409357141658770198894399979072668683980784,
1293057031197354254492734837787589877794726270928548330207620432044965354977033969728286050746677260379041082148547715061130573944681746448426010600323521043071685858172111394167894005910494525030961500671678702398915957634066951081527824863269813529494395676466742681916893897206867312022687525667703460993268563699124475152193832730003819060909881003348905945154434078028746473257404541757641389309014519706410887474263787902463139649265529806489002437011357140967758078534035391301626179400775659512792615908108148455461759241473980269234127051503226322756434188791758947328976266767596156498315441079221262614760542638585560681320600934787879271316472487314501747337179672831110923052129555398224765908065421436040907449389670464
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked95 : HonakerBatch.checks 950 codes95 = true := by
  decide +kernel

def codes96 : List ℕ := [
4733097117439321920970914080417465860362005327108508163908396676783355024706326318518864766751745057707066956175790854327848249515921104557920653001243085308399227813678187118797236787299958355185099725517213915354134795780976198075667363400807395286894771296414157259551920743199349602267871221355822817606049271060355251903420876612133057361536843013470363832708633914878646443800738800392139268170385788064896201824573437539317252838014301290126588577491311609979487613684891083105830288402544331112842557157745023786369429104682513624489223760218715357530018203443151571774650097599898126188695992828076119882943232072459075583852077267065937956387249800635967957723901668271834624901525135289932113613760723232010555909153,
6583099485390991400855390911626971174005974431357988036345648872061350789779464441039918258257539960581306102642067076467341577288186490393209836689284150643741554240522086886756464996617868963999741072302731275611869744573121510640354750794481079827379146338160808831830981680503774396552335412542815625732725870793117720598017762750892383003486605075870354329336329675965327936885740499092852440782553655478439114634960760572681638099712720917744525184222875106621632653624556286518945662699227504841695494947044896839292265818768423148513355637016177297289439168699319956892885021523065993459163661784532237356979776736782109085576745753987758289965430850304652679208901563379495759371899450988763857353590174633968,
106784654017056533097815879323422438271231049452184194784025495164371100432230535037767606411087993317161096649733023710606332076978478747943987008751391240030196169646501456805914742370124621135789811036062546218222547920117382956073473710236446838936324883515644031180425457606488001664407667570933935897721509619203820866567426612964811697483777163403030894756869389996777860983965492655730399879108648513397614451210759510313137918063923078997667018738107525330108541229416847388968456203287334812914299111748882647112260338702920000393809170062205601893155159697438336765698768113588430720152999777788239744164004231777280446486885982267682470636674438351496277331447342125134034606485848733259323319577864136417344,
19301862934904738701624538033602252916036785787593233178617435124265447110124603187628981096166900332324519129399066930883162154971121932351947885310896088515760166459308560286981894497080111284560627730171709692954873580659631071758501131507173127599348660421299390849491444861032499096244126404431625729324222921421708508815331556439789189352169284598438207905304225748196943389654211352356713565271911831982160014239499873602285974906116688538995686558270019047062137996028919550635247653634259993372254354402762187124084969798693767863231687196298719580704945643140849844685919277549268490358050223533585959298843302019894413461659020060762200365286018767927535370449224780767549069082868538315527772898888835501131946787594069025,
1888716975887846938541956398619088690510997780275838464065787706162577826619463738434116098037166488039412040961945487014204982758521618796883666970048397960967290113433335135521169071030020183912350081896623714559990049203834866665219218939783803885723800499478121598924255170181067643176095741679730768899991862366208315505265512761247226072684672587406547546073116977251907286529143961914937984763156207858939290804431984199214552206810305900891499541300378271098459587588789332322126769248847472756343457671652348787176845936950444828047764175655289085461188255545616447027719832076903290995825597312787438549046196043654025515076516100298799423184155488906078443154736198819985321569869564932963681325215691344649971472105563213808,
21943221077068834972615000302671911550605912899481190797702382154194998956720110733450269528312315651012930707598420394297296369726436204433202741486890723580367357290786608924483865119504186127639565671771999139914416385928860256461133584174611970671545423068821977551276444022737524945292426043122632962623924943293563188026467911286709260721726598960693990002324536165136919197327900309538125815255046770546024658826379894652319101119776643769260257792529181282320765936574428403469587847030443828606329929884018437953391890744021711805241002186919436759624082009034989338016903335691780968940954193022453126550418408890353867695332024783995699905819849606017794585484141974636664832541575090840813596519870626168511210529,
1717978595410120490511125194041343320084525814550802735038477713697023780788709728509023357311300227556095935443019632120197826445377955526070731344521321668441119947993524405313821872076172037279098944877014689392495487129874548227959587123999714784293193551235830412714503081298235911562804205392791353410879107799293632644449928449191247682649473170265126739532924992854262130477061154430732853535752006429694677450137823899685155227023999005280012404466846024249777541216075635661571069918247635760125615505211119228653328648019868158480828343281617872006026886797073929096920875029422618840890445341560360198617082632214084751398282644300901132840819908010762518896050352572190482933227818848285038020019814557867284496,
9833727567458523982855133623084722132554283243459491018478034623420313558002510997302049228029135563266107646902209708198286354026937809130957887892966311583924575764608465094745481519308979505047381199703328555131916361556622927467712998596358463208631494041630035895202404547247328755857096978562628474378185266747684985823496078594271540285924438958833043265007253962906627985562897809536187512770751774570753819889254101249742246790607745383669770373511306679558445207086009152534433425505519484354307676480042659986757782360898074820648769212721672025580479141139762389723009693131059151447196358124740956438645823123175483275675412385303924496882045688020042672136838121731974372725206657773209429842052350711456380997616,
52173778628913558791042075105484746346084766193095564156823282800184731555885912898660658983923362598833879368881037048920107659379358486121943647923554416119311484127539941199821403545218130583615467189977076855067811015331363855022085773873942732398806091532310539435316906187248345063184751830017560399888337803257008793545620909970137803256999329715796355701094589933484116206575798445075860190438351103435750926477629016419233861751554397677311917199446663707888090061103846145494044131649564070872351298263321920795038499208004215869680168598490385459709224182459379585536163968394246143262437598362245935303078183665444618536497742257013928676904882550483246156210725098213595927948912896438652215546784128038368985556001,
3408424907778129047956921189806258228980996549833750340923731310437843703777504679804771682859349602340053975653220894288423111399321774523328552376706014034980384308866548970548999716154011255640782929353046627314075966259585796919439108620313670250432558039445248047607112281095317456919483344313842918245662796763468719854619234722831367681343185868620067380126982603502790035789760596561003343996156548654061321336996658125034317723600090126149267330706917140206102082183185707800134859536211792750275252548697518851318029442548736791053879430939559641444828239771396503799437360441013443777740788232011344126799030630844954226258450428330460815346500236177599231772143117354394664945459822580242395588618443333425957222785980432
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked96 : HonakerBatch.checks 960 codes96 = true := by
  decide +kernel

def codes97 : List ℕ := [
414054305702535062149833723938401243556128286687893316801735584263869930449663552743939132053687366426326175632137358660161329352588265662499525785786467014467087115799033094122177145346326215684937301563469819556016594604963785018210970791442498185769566374838231057789198643080241671561476539072878559710695912911317168138166567686078334751039744411696106965838035293571437391556450216307468511664045677345759642324066086764020658828673508275402789191550082342973047859296456083566119605476144856971821068678987858334258271071811440595418879077179357924905680873061597877782256420776347124156889829324625955162922663929313837467747321558237589504287697754392066975102294998072898784764656111352370521115139632711045978490200761663243669488,
460688803830933673089996585474199850213894667402275625873911694578867117666391019425452050895173997197488088295721056746333070621370264400256252112852305496338279326990913519369541735727396042279927462717989703010383409727381188486764326710874394817149223278213219727428053960009585067594672800787822252788608304568117057409603333932909515096018897461341485069431552394644868602926745340696817559125482124828633581118013212259639357016230854391292680046807931598182973501003875078373748152810811078917740617887091817264972555579418402466291330862455075076013160169764482846196402322834040244418547185666190516169986456210856556028473637909194681736432607203703566096218898422892403615295443562012579425334207796818743991471824960,
26622084610931092271917843873685804766430204489056589636184634821776698604124258403657828891806068648802463067060305967033777045379495318952506133515768220003029669649134523943705856517360108788812359254149260739145858941894140455064147399402382748617988986615784346274060839638181926599941560191739304751374190957858381562936309991979604539574302354204568762504146742629718621021725641880738831146705589350596924755435109595468972737362929059361547585255899249143260871685108541590681450852144151033544295430324189549841468803998229655384819480232819275825390953264025490282420715899330161177807038984831669720717716990438656597843218977393466240935291799078618842453020705859416060351579749690321702353179255571271202661409,
3319167816191967940584140732671891976906162833872898878006729713666977910666282635576300431001769039295093686772680665016987065040534797928439963382571997896983376503930282242003946547523709542997838452152925909530504790256329931576295381577314304244375773630208624284133249673786550835501827898958996339371604999452595772200944796227776503910597089030269852039369750430684228513234796631573517403327308176867784608110718234952872401852797294029499459226975810645345347835837587330054299322597470169456865950804405781593235776298151458743814455924298508077558629895501829904750219868448778725617819855758084928644258558936424323014137616059545958073058817013688814660858954960755612213963790364981172536942725334305437367017656304,
34309659498670799321942152273531814003278411123525307631803293910301815786073443843571570066624154114240028588050323184645018594983432891401596049221342006359980181856535906899953695643015991979550201831633436456661425439554266347738786693723628091375368032591655036775302778737263683061827289596293094601540660384464038694322390764647539689225530500195592041426851481425771213909835462984615647982170124245917504609136284578084204488424909694789267465828120601567279330361725670366185003232296932701405388111318362408680065004844234843961597517480405642472084574372990977676840069304410254121130915514007382404788224005030339696648345214503980213273142330658869265811065553743098349806979948306703165688880334844193953830577337131072,
1937756874567673717370527868106002072255421872056558237584943375554145226089139361110029291254454215342138994064203261464753873431101914633426913778492661739635380124400236994939066637135215333006326276224715670550062289988175026252943525465237880807016549955435969956027647185328173062306691418742271184470874697565486827388798617510205752548068171493607619724540321590875653392765016080815358264707557106894302959840255516141793977561020419974776102272944818409176532893000740050592190844862610501444714110019922178222144783443134772161195399572973027894005980841699760601192327084594308049014217866014741102086157176169130449331919368098369954338656115592671562660463162779948864530529993035648322917332654424147451335764155822022120010971898913,
313018105291061633623077393034173925975036033065216431304079301798036189492847274635965998303845495479986707713700352058826607297312224457195109704582308557519226192204996558903901793257374613988161146813607888791344808858249729170937473897880999561094022074317771979169003524457041220461942255844642524295279219529602172672690474380639112864515781243102619660133938581804644459726178656962013525251068253445145844631596475136523261319901550552521113125513974226703918835435958658840158417029998586651263101266549567930511332607683831513148969429550513055255211698941734734273276961325179286688037849160166499275577606953471369861821890638848232269888899668453556083276290706807107021221317239322758974610228126993138874044400,
559388210829239410031948253803455889571583960111458020942935557486762500717855127314749657839599314703751208581503538178139181974420521346077727290096880759635033725570876347885849655349208379316531721755443886482188319940958428140824805203736111682021656717832069189351833464540934140094817684851259936487340571685514338014573621616275685267884475203413191896551987693175935586444874124523063093438382698226636248225478386299951636575425074048021248754863850599523525814476999704034374511188785431505789139866549547059117239932108728776539865463859710900013238633117529263794674725780815903318923133655441590891117074071694120172722435913726876711040860055753417202875511655032581044275169963234203177210309909257316574376326005654627361,
388102196263945462062906950490289600120687905850947240398374620683928759160674918189843785572544485949297081387416192386173119201057416547436460037178348963953687467764100711844378770541742120233118114412140211265016316416640468523927032175620244652845970784391277332250130290521218721293357598469178748296838538422145118907727589890561048495785123096388548043801303844406680645333662779694317863749952337065256938738340249498972396720575170041382948071932041625543369405503841196339673649313212206956212911629647592174443570243971485880282569990284353376536987656536717698082346565686337738049152364816559879855980266246933986196501251017369997174491474959659881204170793511944811968357145808799729188889734696357814788434139152,
5059041354524734478911261507830001738314980455671453487094633642981238920492383023811079640565733734441474984446210792662298490836536930284742760225696683257794033990208172563811207387019771305067982476632593186954091012112516433191201407261303010693846368729813278187607807891300205641537605063084495890432178096133844166579302584424942439058236000778842787031961319238580693576703225819555049123165889160076450841705724940271821464721545414658673825575326429386806854951711502688696298606475440453379815687310795785269472580537243337931399750852257840970807302694785222647763255984555573719424987168571853607297479758023780335979506292621767531927286117404392623236866082802380882696393176865546838758246885341647878326569399926042313242933191815188464
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked97 : HonakerBatch.checks 970 codes97 = true := by
  decide +kernel

def codes98 : List ℕ := [
1234609005630300647406726093326711939571814857718664222184412447337394947193849726093795390119819504332255521702564612665448570034943220369733677601009375573377338473117385105222350620039654645090334409333228219859937887419790084684463773672851099960133154224459866551848256558554989654786181192376471658435577513569195970309273518265474428174431488985950601411983358653024662186749254402218746853253693608743282230371062003448117425435485551805197540124065197722376450090201890837713628333842836499084455267456410782680514953347378353925220269260421267432963279643286459697998586625603004493763923213430917187415130515163306222392474584979474461946719290154828323464953388874888623889735026416460004096645051547274864245106380358601890931745,
4917034362826078689906066149253839779468079331645440501692100256555290294240061123612999170976656416385893095078221018275814896377011369515752770960785538713363289801057185184379962713590625060890895922675043080030602231226479736933073744604480380027646090499970969078505351002128509184186922516506272223909169671801867880742577887735484111271904119227415075254351895913569801891625297053680716303711885754534746705081580108421577407179509239985308322169820811305506859251608692836952479659333788760976822058218062582535012772130944652112765070037702709381894637961196562780430294264447441018605852254835270161193432765646641660426016658595155984259537186136952204254371952415618488888061672940927359147435483953724215542126608,
118243834497296872089829499912406350105640773283872186679205944845386569126941580901395590882631764112282839111477709436221719211757451276204470082213263506248502257731862043874655249284034435208932550771830263775368641536024321584750717316419793042340815187820021953387929803650269961105702107854757701054498917778799537315512973910475394789859107790157511542496564282623467576256823449763142956486444422024707480596821972067852326357174055585766340116458834167444944837986483082473288046745354435206927572642851828526717169109244144853818468533161153471511273651558036377614459324510750690293667287495411597338354645699896389825872723806376562697115389123985409793621655469602926125559026026983923649521147365097411695434780656,
49855373500963867058261137660075809340458198748474960950525958737250824474184838824300173231140791647900378786474745376691380930828797889122514235069092083164538934457446671389802368825179616566270689553759919228646753377247604394116590620618494678391375656983317107941523288761523487015955267255522484307468795380825152987794604366919846422297638005778510217255934332246379392344444491792297795445544883705425090803349455831552895244741686169655969862065447243111624605754444924978570489176310946903098948950329966938687377998513650401094118556535497218372248009222587797611266046684388254261056372793095821645977369922489986360462767270809842074607261317116389097871625240346755315505667361559096137748818358551878755233857318937486286912,
1028451715647842072357121805754016225550392078850645017508765376022483238624946121767270512704937199269369418897132670979571953915490609070124197126280746630152726496396238618011557252878639280238603891307055914401960719440106016024576127150472046326443006833729907345530054104143855049902784840987524439476715254579267003249792525946020580764474796133684128652265244853163295894343349643439684658231879724460474832724552805174757931579421086202484944485985890660263948703708677508125799548547423778159034244766369079756969040865755657947694776778456791408248479074774795151973225597234007858267521657010551963982633413316791172043231200350465727106028109400817731446464366973453700341728991717158525101608287549344823623793876925505508858094707745,
1112846677470115077562750414025516483808690282856178283300821578468413594445439550798434472592610081733892126302298739931768737835648022938904202321212423079361960549425301880829371154628635220624494571593331696102123727049822292744876018850193859617169958129236633488635757251918550702641339876699310628215218074925059695084595036178088744314673948467938725129742988638043009826169514591040189510597772878320488756786537252608498248002363573722071316221935877557947973329787032004511327698974307031908566228521914926366756544783303189373805903879361928280524657386840802366986110815263146272268157247628212700364882813071336128036283701579317398585283491081384933234765434069751113494231794911041031149859057432157854024589820703002608,
2012547436904615126861698812803642238204343102339459553056078609413700458687150980201565913999749245763835094841452507732167047604313592293791207032453806755800144763100152391122695934152855767458177485381971342180892097824911614165944281420875329668952172928258038965456954367278291516261023477365850005532509734095765540852241912470079160750572524963145218211766326625287525665215924853630508488835700909305177747975064228460716833816647305027170017795359736077297345411124217110279097847876629405563767640099649905563044187888940235234487338629465310355355263113824521572615006617608218109853574343444816999407228038739042503954279159098519551825015212786883531660583162291186154736228170815774563575790948812703847386488278681549304356223201165567692759104,
26140313152154223406088300336685225578318156765768681434650572708317401177334288908698614526725923939866774906138813767584128201642329878506585021867591597980827275479298034238299608226206803409504670138007311710914852280686136856598011396126208740941738601727490367270856144308009492928432061693172110438025521493303895065122551980508278121407162683596544188842648530263700024332560595379779297529952023076181020391406830011479863136158585294022003141213799690645036320146689386716911816753645501020233333128358278072778325001130753121786865017765978432294867140720526653824194119267813729658870987381663759458403784806723791635905337508476475392156972819460498756779682654616932493970024568478430638101902019789984356869855397712384559231742796833,
4685459330800371266889321605400444157358329901056281639341883091268257831438706819718830564942284737403518956274586583084877923910121663479808234231799771143233491450643656621689492775609807987281696653369133642917072480694418609222611118678018271999103163489698128711091993995902129823952014474254811794628434158049170955855747874210133852206236693954957400090410240032859016930287938929846679934211164487287780265688781455228239774488556850848300043824156462813540429578821708659901228318403078070124053355414053970023844979122106472350455163680651723189779539320980539869904920665619810331828107914079718600247756626849660508652249042191980701158436117162952254874310496322791695703967177486448078494689946736474142781415328993433520886338539504,
19223264561124211087449721175734436364641440800923678316276157995948269354291802616964022290289971651615217414909582778958698189951646644994534208361626542565009549988968929539617324386877440948065325152220218872068980837547566474727251003354516948715681616536224600769731179247170688387059743789287505075076330654579739552721684638039996093928689269018049094850369584052322323593318884750963832495348760668338630786386707800247208769936626310554473608837251517011954849699280766576428075558607068055290079665703381139434201357393997260620422381868327642560940716009628230073614556318200764364227289974508126473749393131262021112851974853121150093774356889506685547368883963030300550543400673686299907681957975855492921950324275841963557547143144481
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked98 : HonakerBatch.checks 980 codes98 = true := by
  decide +kernel

def codes99 : List ℕ := [
3528710459654436029206595063284981054744999857981065864887312527594331917842024167377437251260405982339194565372904508609521051724566700253411538541536484077476139814817775621858505779828197124688174144670967578798878603435532741434967558058500004670610003093574940541340511097808742311067354739216730893543657899650350022798702370744293232605663086773158018209863051922561649341605437875799898002542918555482803730486958024197313893002097382731076228502355194841559669201021353387406735714554921170494140881067025498621145185842643453284174912349621062317163017044230364078230681606805956819844045129141999514084052547874339128636749588125945835035616690415017027730670393771889222525929575614084404256363123302462511368388467118800143250331664,
117192704757117901588898421265784726169435706200339167233793738362525821115868601798838218198975192822507405566542323626391125266905231413450446330352407807327266734876042136508280850660439932933083683322527128919371363767283713265716317397314598506761712464924762991611378394383392960080567237554883933403953494920727102764774595830029923881928160965453040432183193860301570104258328835376818464912754611086381577688007844852113142005627496153426087683251226352883997782198054987457443760764630922385051453740211186705397255660029405728218287555900712770703111569761890457504914032949376807008972646822890610847608840576606687331860697338929173129151447189380776553964531933280442616560119942141763319670156402554988643021029887984,
1309192562711787317742240434906790712915567650000341795716143107475065447756806916718590844202223803212307040370038330558874549200365902513858973156305100041848262276275033982935421955291569609815946534948445761405196627163136632917652807641166370795305818585133502766592422328923480707465721546972160790199392990106294690931378911164448225403047684076990724087862889951462912019391801993619204823652037188474272512992932722689570940367530030556770313608148654952312972846569096656686475691216683543237084483100538140297005407270949095416186912698786451819949971887547691536726267336062516447392428453525868992378792045017186305099495239075160191797262800109730640803409332964809081318537588280783153573385490657298476092638732261729249560489397202265121,
4185966232359894848755548259348215422883512915443557060925426824700195810739857356292902244470830654516794518476156855766325020347318195779614510249141612334417053581743272003117060982187187520838730162855723369828047624142761427305917074715890715384447666962130824032892495966383985659802684820921078140140570544042394628561230491541931885771406180357834174215407613741455874998218219281821387238972933961187334167065226503544520234401688238360553944375495658500561440931483115025986276944455946303644699977938661255963673880447271927834986472294376139636879139446969331529526463361205212650410610198444329765402806606474285006080251596818795969244370227549685959804041811987892711178917538647819319158132791931044186559294183440,
7794997613188906830766124215008920640064412308907024672506409237342037329430814623799781038719146164839692960891086357791538224167928753493560443877830875575534051804955044512525384459285400003351211739714557845345857904601190263972603401434778441887513708279008420265849983504221239724390365865833623060281291728577238620999908446180816954551460092427048060320950502584058830631930029305034850512303862410187243045707929991348171299127064028952581214387115002940618675848595324627335373298071485005813012946972548526933917779523883851223273844331602961824678989377608066201710646661513184076022971183186311605759725684859862489724502540936070153479109499787392902322630365266789975808517369839090522926692664909403145615529925833126269768382271472,
24383505583480216264748117383023049679962671269745048775438472267494011644407603186144683626841679136198242621208627424554756665422580331597014682915157700455599709731681574541862482511984315336010953647672163374898722278481288820757653336775621145905121431129787431856904114665966002258536716505850111142235828432461668668372699805529316911684808078737129276717567103595746557115389934313545079756543310468745839807475098091142248984387188686118147158455662056405976342697015371895746980736976651153809447160079862526877364590511118597676236963232942474512008746001500833929203665296929348763304003634861706704133341650778335360697081482089932512324826485334395409848751604770176615530156245285239108788282665163222957959542105215483984803884101034172480,
19527793203725651994126047847259173641690968699086314080832341452799879243765552514340622847977735056158769295923395166686154012463157880318370856321628132565255297689580130314178128731148063858170854745051109504497422283395348644156587784448740772918658952837143178419216227013475009324959195215683081955903736649757342512220351096068624680463630782342250756399489821235921453068990032503830581314389704364682734919305384326333577403084941964086928848611243808222993350635539770654962945997487835755807428744333017627158673648135799410389101296730984299778655082111305505603085323887709096300927987859627611026140047336043077126555960469630828280374349178297278296692822773666833455692998125407782223763133801549112174254347058145013404801197089,
180634169061448924827435495413324122305536649226136415450639026461112496415485341398815619303024606368832969465354054522486165255760940909956104560059076886837227756455545267233910575871660800287307774264021856870489988338743985490620453643799821257011677977473434159532668474399287437379078317964437819659572183558476956666472775035583421822780173113088041851082850467771359862349807378396789689532782207633956758023464034790643986908097386024243658067065073334059371753185556764999780310741678179620715264215350264095325417915799263009997731766189664724788769251019780041385595014403238532131838783401793769094285921572047694996048530711936567408330155275753944338472322870016147282568569306872085386743577970340374852034610008755447849729118192,
1270769376659483165154863700569673835945769117971227422970357448710397265267492053761983785987023872786985862194398283063935389955343121455817312258530418530772977958959533367076387407906330563464886866401810907034321352899579220457910526658810539207569579364139851266004329305116920287464965271245533662820518592049968671246232623496616622017502537021384166488176541097560231056658439728171201618500486547502808078307771516128088147110009908242595065080298679337320592806853968479759460720042201166239465043135777164801554411294299777885091224811691838281282305407847325655485075306882241841251527398835212045630526347968472656964134899207981144930343830442161383222870469540416152966678896042980633364407652545577988633157860532392220999819059264,
40928405928558875628210905231007568606141127428142074576353628469035769546780952904707800263075688352409033128874033314027402971256518146524866350118375937949256796573556339942809215932049885697508075002058920266432458744074378864400972917096760140796144437527178686569797835637756146558471968986028311757542653806522822582920298059253526455525443579778194050507836024222073357733185828797981929441499558964595155550813491741732464305564584938169824797858141340530549126260628451632102830612050410134222090623068887893086182188144255667575318837576062617852415083308983007864499952247079291658650296629558991467041318882498737885308130817107632605513120191070486608561723848634953043922389185459758610464307815295273563527210907630646639141610529
]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked99 : HonakerBatch.checks 990 codes99 = true := by
  decide +kernel

def codes : List ℕ := codes0 ++ (codes1 ++ (codes2 ++ (codes3 ++ (codes4 ++ (codes5 ++ (codes6 ++ (codes7 ++ (codes8 ++ (codes9 ++ (codes10 ++ (codes11 ++ (codes12 ++ (codes13 ++ (codes14 ++ (codes15 ++ (codes16 ++ (codes17 ++ (codes18 ++ (codes19 ++ (codes20 ++ (codes21 ++ (codes22 ++ (codes23 ++ (codes24 ++ (codes25 ++ (codes26 ++ (codes27 ++ (codes28 ++ (codes29 ++ (codes30 ++ (codes31 ++ (codes32 ++ (codes33 ++ (codes34 ++ (codes35 ++ (codes36 ++ (codes37 ++ (codes38 ++ (codes39 ++ (codes40 ++ (codes41 ++ (codes42 ++ (codes43 ++ (codes44 ++ (codes45 ++ (codes46 ++ (codes47 ++ (codes48 ++ (codes49 ++ (codes50 ++ (codes51 ++ (codes52 ++ (codes53 ++ (codes54 ++ (codes55 ++ (codes56 ++ (codes57 ++ (codes58 ++ (codes59 ++ (codes60 ++ (codes61 ++ (codes62 ++ (codes63 ++ (codes64 ++ (codes65 ++ (codes66 ++ (codes67 ++ (codes68 ++ (codes69 ++ (codes70 ++ (codes71 ++ (codes72 ++ (codes73 ++ (codes74 ++ (codes75 ++ (codes76 ++ (codes77 ++ (codes78 ++ (codes79 ++ (codes80 ++ (codes81 ++ (codes82 ++ (codes83 ++ (codes84 ++ (codes85 ++ (codes86 ++ (codes87 ++ (codes88 ++ (codes89 ++ (codes90 ++ (codes91 ++ (codes92 ++ (codes93 ++ (codes94 ++ (codes95 ++ (codes96 ++ (codes97 ++ (codes98 ++ (codes99)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 200000000 in
theorem checked : HonakerBatch.checks 0 codes = true := by
  unfold codes
  rw [HonakerBatch.checks_append, checked0, Bool.true_and, show codes0.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked1, Bool.true_and, show codes1.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked2, Bool.true_and, show codes2.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked3, Bool.true_and, show codes3.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked4, Bool.true_and, show codes4.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked5, Bool.true_and, show codes5.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked6, Bool.true_and, show codes6.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked7, Bool.true_and, show codes7.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked8, Bool.true_and, show codes8.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked9, Bool.true_and, show codes9.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked10, Bool.true_and, show codes10.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked11, Bool.true_and, show codes11.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked12, Bool.true_and, show codes12.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked13, Bool.true_and, show codes13.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked14, Bool.true_and, show codes14.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked15, Bool.true_and, show codes15.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked16, Bool.true_and, show codes16.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked17, Bool.true_and, show codes17.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked18, Bool.true_and, show codes18.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked19, Bool.true_and, show codes19.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked20, Bool.true_and, show codes20.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked21, Bool.true_and, show codes21.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked22, Bool.true_and, show codes22.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked23, Bool.true_and, show codes23.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked24, Bool.true_and, show codes24.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked25, Bool.true_and, show codes25.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked26, Bool.true_and, show codes26.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked27, Bool.true_and, show codes27.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked28, Bool.true_and, show codes28.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked29, Bool.true_and, show codes29.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked30, Bool.true_and, show codes30.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked31, Bool.true_and, show codes31.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked32, Bool.true_and, show codes32.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked33, Bool.true_and, show codes33.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked34, Bool.true_and, show codes34.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked35, Bool.true_and, show codes35.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked36, Bool.true_and, show codes36.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked37, Bool.true_and, show codes37.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked38, Bool.true_and, show codes38.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked39, Bool.true_and, show codes39.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked40, Bool.true_and, show codes40.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked41, Bool.true_and, show codes41.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked42, Bool.true_and, show codes42.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked43, Bool.true_and, show codes43.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked44, Bool.true_and, show codes44.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked45, Bool.true_and, show codes45.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked46, Bool.true_and, show codes46.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked47, Bool.true_and, show codes47.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked48, Bool.true_and, show codes48.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked49, Bool.true_and, show codes49.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked50, Bool.true_and, show codes50.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked51, Bool.true_and, show codes51.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked52, Bool.true_and, show codes52.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked53, Bool.true_and, show codes53.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked54, Bool.true_and, show codes54.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked55, Bool.true_and, show codes55.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked56, Bool.true_and, show codes56.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked57, Bool.true_and, show codes57.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked58, Bool.true_and, show codes58.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked59, Bool.true_and, show codes59.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked60, Bool.true_and, show codes60.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked61, Bool.true_and, show codes61.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked62, Bool.true_and, show codes62.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked63, Bool.true_and, show codes63.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked64, Bool.true_and, show codes64.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked65, Bool.true_and, show codes65.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked66, Bool.true_and, show codes66.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked67, Bool.true_and, show codes67.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked68, Bool.true_and, show codes68.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked69, Bool.true_and, show codes69.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked70, Bool.true_and, show codes70.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked71, Bool.true_and, show codes71.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked72, Bool.true_and, show codes72.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked73, Bool.true_and, show codes73.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked74, Bool.true_and, show codes74.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked75, Bool.true_and, show codes75.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked76, Bool.true_and, show codes76.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked77, Bool.true_and, show codes77.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked78, Bool.true_and, show codes78.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked79, Bool.true_and, show codes79.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked80, Bool.true_and, show codes80.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked81, Bool.true_and, show codes81.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked82, Bool.true_and, show codes82.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked83, Bool.true_and, show codes83.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked84, Bool.true_and, show codes84.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked85, Bool.true_and, show codes85.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked86, Bool.true_and, show codes86.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked87, Bool.true_and, show codes87.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked88, Bool.true_and, show codes88.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked89, Bool.true_and, show codes89.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked90, Bool.true_and, show codes90.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked91, Bool.true_and, show codes91.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked92, Bool.true_and, show codes92.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked93, Bool.true_and, show codes93.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked94, Bool.true_and, show codes94.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked95, Bool.true_and, show codes95.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked96, Bool.true_and, show codes96.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked97, Bool.true_and, show codes97.length = 10 from rfl]
  rw [HonakerBatch.checks_append, checked98, Bool.true_and, show codes98.length = 10 from rfl]
  exact checked99

set_option maxRecDepth 1000000 in
theorem finite_dense (n : ℕ) (hn : 2 ≤ n) (hlt : n < 1000) : HonakerDense.Dense n := by
  exact HonakerBatch.block_dense 0 1000 codes rfl checked n (by omega) (by omega) hn

end HonakerCertificates

theorem OMA.solution : OMA.R_oeis_a047873_R1.H2 := by
  intro n hn
  have h : HonakerDense.Dense n := by
    by_cases hlarge : 1000 ≤ n
    · exact HonakerDense.large_dense n hlarge
    · exact HonakerCertificates.finite_dense n hn (by omega)
  simpa only [HonakerDense.Dense, HonakerDense.triangle, OMA.S_oeis_a047873.t] using h
