import OMAStatements.S_oeis_a295622

/-!
# Proof of OEIS A295622

We prove that for every `n > 4`, the number `count n` of rotation classes of pairs of noncrossing
diagonals of a convex `n`-gon with a distinguished cell satisfies
`8 * count n = (n - 4) * (2 * n^2 - 4 * n - 5 + (-1)^n)`.

## Proof outline
1. **Cyclic group action:** `rotate n j` acts as a `ℤ/nℤ`-action on `diagonals n`, preserving
   the crossing relation and hence inducing a `ℤ/nℤ`-action on `configs n`.
2. **Burnside's lemma:** Summing stabilizer sizes over orbits gives
   `n * count n = ∑ j ∈ range n, |Fix(j)|`.
3. **Identity rotation (`j = 0`):** There are `D = n * (n - 3) / 2` diagonals and `n.choose 4`
   crossing pairs of diagonals, leaving `D.choose 2 - n.choose 4` noncrossing pairs and
   `3 * (D.choose 2 - n.choose 4) = n * (n - 3) * (n - 4) * (n + 1) / 4` configurations.
4. **Nontrivial rotations (`0 < j < n`):** Two distinct diameters always cross, so no diagonal
   in a noncrossing pair can be fixed by a nontrivial rotation. A fixed configuration must have
   mark `none` and swap its two diagonals, forcing `2 * j = n`. When `n = 2 * k`, every
   non-diameter diagonal pairs with its half-turn image into a noncrossing fixed configuration,
   giving `k * (k - 2)` fixed configurations for `j = k` and `0` for all other nontrivial `j`.
-/

namespace OMA.A295622

open OMA.S_oeis_a295622
open scoped Classical

private def rotCfg (n j : ℕ) (c : Config) : Config :=
  (c.1.image (rotate n j), c.2.map (rotate n j))

private noncomputable def orbit (n : ℕ) (c : Config) : Finset Config :=
  (Finset.range n).image (fun j => rotCfg n j c)

private noncomputable def stab (n : ℕ) (c : Config) : Finset ℕ :=
  (Finset.range n).filter (fun j => rotCfg n j c = c)

private noncomputable def nonCrossPairs (n : ℕ) : Finset (Finset Diag) :=
  ((diagonals n).powersetCard 2).filter (fun ds => ∀ a ∈ ds, ∀ b ∈ ds, ¬crosses a b)

private noncomputable def crossPairs (n : ℕ) : Finset (Finset Diag) :=
  ((diagonals n).powersetCard 2).filter (fun ds => ∃ a ∈ ds, ∃ b ∈ ds, crosses a b)

private lemma mem_diagonals_iff {n : ℕ} {d : Diag} :
    d ∈ diagonals n ↔ d.1 < n ∧ d.2 < n ∧ d.1 + 1 < d.2 ∧ d.2 + 1 < n + d.1 := by
  simp [diagonals, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  tauto

private lemma rotate_zero {n : ℕ} {d : Diag} (hd : d ∈ diagonals n) :
    rotate n 0 d = d := by
  rcases d with ⟨a, b⟩
  rw [mem_diagonals_iff] at hd
  simp only [rotate, Nat.add_zero, Nat.mod_eq_of_lt hd.1, Nat.mod_eq_of_lt hd.2.1]
  have hle : a ≤ b := by omega
  simp [min_eq_left hle, max_eq_right hle]

private lemma rotate_mod (n j : ℕ) (d : Diag) :
    rotate n (j % n) d = rotate n j d := by
  simp only [rotate, Nat.add_mod_mod]

private lemma rotate_add (n j k : ℕ) (d : Diag) :
    rotate n j (rotate n k d) = rotate n (k + j) d := by
  rcases d with ⟨a, b⟩
  simp only [rotate]
  by_cases h : (a + k) % n ≤ (b + k) % n
  · rw [min_eq_left h, max_eq_right h]
    simp only [Nat.mod_add_mod, add_assoc]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    simp only [Nat.mod_add_mod, add_assoc, min_comm, max_comm]

private lemma rotate_one_mem_diagonals {n : ℕ} {d : Diag} (hd : d ∈ diagonals n) :
    rotate n 1 d ∈ diagonals n := by
  rcases d with ⟨a, b⟩
  rw [mem_diagonals_iff] at hd ⊢
  simp only [rotate]
  have ha : (a + 1) % n = a + 1 := Nat.mod_eq_of_lt (by omega)
  by_cases hb : b + 1 = n
  · have hb' : (b + 1) % n = 0 := by rw [hb, Nat.mod_self]
    rw [ha, hb']
    have h0 : 0 ≤ a + 1 := Nat.zero_le _
    rw [min_eq_right h0, max_eq_left h0]
    omega
  · have hb' : (b + 1) % n = b + 1 := Nat.mod_eq_of_lt (by omega)
    rw [ha, hb']
    have hle : a + 1 ≤ b + 1 := by omega
    rw [min_eq_left hle, max_eq_right hle]
    omega

private lemma rotate_mem_diagonals {n : ℕ} (j : ℕ) {d : Diag} (hd : d ∈ diagonals n) :
    rotate n j d ∈ diagonals n := by
  induction j with
  | zero => rw [rotate_zero hd]; exact hd
  | succ j ih =>
    rw [← rotate_add n 1 j d]
    exact rotate_one_mem_diagonals ih

private lemma crosses_symm {a b : Diag} : crosses a b ↔ crosses b a := by
  simp only [crosses]; tauto

private lemma rotate_one_crosses {n : ℕ} {d1 d2 : Diag}
    (h1 : d1 ∈ diagonals n) (h2 : d2 ∈ diagonals n) :
    crosses (rotate n 1 d1) (rotate n 1 d2) ↔ crosses d1 d2 := by
  rcases d1 with ⟨a1, b1⟩
  rcases d2 with ⟨a2, b2⟩
  rw [mem_diagonals_iff] at h1 h2
  simp only [rotate, crosses]
  have ha1 : (a1 + 1) % n = a1 + 1 := Nat.mod_eq_of_lt (by omega)
  have ha2 : (a2 + 1) % n = a2 + 1 := Nat.mod_eq_of_lt (by omega)
  rw [ha1, ha2]
  by_cases hb1 : b1 + 1 = n <;> by_cases hb2 : b2 + 1 = n
  · rw [hb1, hb2, Nat.mod_self]
    simp only [min_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _)]
    omega
  · have hb2' : (b2 + 1) % n = b2 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hb1, Nat.mod_self, hb2']
    simp only [min_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _),
      min_eq_left (show a2 + 1 ≤ b2 + 1 by omega), max_eq_right (show a2 + 1 ≤ b2 + 1 by omega)]
    omega
  · have hb1' : (b1 + 1) % n = b1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hb1', hb2, Nat.mod_self]
    simp only [min_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _),
      min_eq_left (show a1 + 1 ≤ b1 + 1 by omega), max_eq_right (show a1 + 1 ≤ b1 + 1 by omega)]
    omega
  · have hb1' : (b1 + 1) % n = b1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hb2' : (b2 + 1) % n = b2 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hb1', hb2']
    simp only [min_eq_left (show a1 + 1 ≤ b1 + 1 by omega),
      max_eq_right (show a1 + 1 ≤ b1 + 1 by omega),
      min_eq_left (show a2 + 1 ≤ b2 + 1 by omega),
      max_eq_right (show a2 + 1 ≤ b2 + 1 by omega)]
    omega

private lemma rotate_crosses {n : ℕ} (j : ℕ) {d1 d2 : Diag}
    (h1 : d1 ∈ diagonals n) (h2 : d2 ∈ diagonals n) :
    crosses (rotate n j d1) (rotate n j d2) ↔ crosses d1 d2 := by
  induction j with
  | zero => rw [rotate_zero h1, rotate_zero h2]
  | succ j ih =>
    rw [← rotate_add n 1 j d1, ← rotate_add n 1 j d2,
      rotate_one_crosses (rotate_mem_diagonals j h1) (rotate_mem_diagonals j h2), ih]

private lemma rotate_injOn {n : ℕ} (j : ℕ) (hn : 0 < n) :
    Set.InjOn (rotate n j) (diagonals n) := by
  intro d1 h1 d2 h2 heq
  have hk : (j + (n - j % n)) % n = 0 := by
    have hlt := Nat.mod_lt j hn
    have hdiv := Nat.div_add_mod j n
    have hmul : j + (n - j % n) = n * (j / n) + n := by omega
    rw [hmul, show n * (j / n) + n = n * (j / n + 1) by ring, Nat.mul_mod_right]
  have hinv : ∀ d ∈ diagonals n, rotate n (n - j % n) (rotate n j d) = d := by
    intro d hd
    rw [rotate_add, ← rotate_mod, hk, rotate_zero hd]
  rw [← hinv d1 h1, ← hinv d2 h2, heq]

private lemma mem_configs_iff {n : ℕ} {c : Config} :
    c ∈ configs n ↔
      (c.1 ∈ (diagonals n).powersetCard 2 ∧ ∀ a ∈ c.1, ∀ b ∈ c.1, ¬crosses a b) ∧
      (c.2 = none ∨ ∃ d ∈ c.1, c.2 = some d) := by
  rcases c with ⟨ds, m⟩
  simp only [configs, Finset.mem_biUnion]
  constructor
  · rintro ⟨ds', hds', hm⟩
    split_ifs at hm with hnc
    · simp only [Finset.mem_insert, Finset.mem_image, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩
      · exact ⟨⟨hds', hnc⟩, Or.inl rfl⟩
      · exact ⟨⟨hds', hnc⟩, Or.inr ⟨d, hd, rfl⟩⟩
    · simp at hm
  · rintro ⟨⟨hds, hnc⟩, rfl | ⟨d, hd, rfl⟩⟩
    · refine ⟨ds, hds, ?_⟩
      rw [if_pos hnc]
      exact Finset.mem_insert_self _ _
    · refine ⟨ds, hds, ?_⟩
      rw [if_pos hnc]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd)

private lemma rotCfg_zero {n : ℕ} {c : Config} (hc : c ∈ configs n) :
    rotCfg n 0 c = c := by
  rw [mem_configs_iff] at hc
  rcases hc with ⟨⟨hds, _⟩, hm⟩
  have hsub : c.1 ⊆ diagonals n := (Finset.mem_powersetCard.mp hds).1
  rcases c with ⟨ds, m⟩
  simp only [rotCfg, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext d
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d', hd', rfl⟩; rwa [rotate_zero (hsub hd')]
    · intro hd; exact ⟨d, hd, rotate_zero (hsub hd)⟩
  · rcases hm with rfl | ⟨d, hd, rfl⟩
    · rfl
    · simp [rotate_zero (hsub hd)]

private lemma rotCfg_mod (n j : ℕ) (c : Config) :
    rotCfg n (j % n) c = rotCfg n j c := by
  have hfun : rotate n (j % n) = rotate n j := funext (rotate_mod n j)
  simp only [rotCfg, hfun]

private lemma rotCfg_add (n j k : ℕ) (c : Config) :
    rotCfg n j (rotCfg n k c) = rotCfg n (k + j) c := by
  have hfun : rotate n j ∘ rotate n k = rotate n (k + j) := funext (rotate_add n j k)
  rcases c with ⟨ds, m⟩
  simp only [rotCfg, Finset.image_image, Option.map_map, hfun]

private lemma rotCfg_mem_configs {n : ℕ} (hn : 0 < n) (j : ℕ) {c : Config} (hc : c ∈ configs n) :
    rotCfg n j c ∈ configs n := by
  rw [mem_configs_iff] at hc ⊢
  rcases hc with ⟨⟨hds, hnc⟩, hm⟩
  rw [Finset.mem_powersetCard] at hds
  refine ⟨⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    exact rotate_mem_diagonals j (hds.1 hd)
  · simp only [rotCfg]
    rw [Finset.card_image_of_injOn ((rotate_injOn j hn).mono hds.1), hds.2]
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rw [rotate_crosses j (hds.1 ha') (hds.1 hb')]
    exact hnc a' ha' b' hb'
  · rcases hm with hm | ⟨d, hd, hm⟩
    · left; simp [rotCfg, hm]
    · right; exact ⟨rotate n j d, Finset.mem_image_of_mem _ hd, by simp [rotCfg, hm]⟩

private lemma mem_orbit_self {n : ℕ} (hn : 0 < n) {c : Config} (hc : c ∈ configs n) :
    c ∈ orbit n c :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rotCfg_zero hc⟩

private lemma orbit_subset_configs {n : ℕ} (hn : 0 < n) {c : Config} (hc : c ∈ configs n) :
    orbit n c ⊆ configs n := by
  intro c' hc'
  rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
  exact rotCfg_mem_configs hn j hc

private lemma orbit_eq_of_mem {n : ℕ} (hn : 0 < n) {c c' : Config}
    (_hc : c ∈ configs n) (hmem : c' ∈ orbit n c) :
    orbit n c' = orbit n c := by
  rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
  ext x
  simp only [orbit, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(k + j) % n, Nat.mod_lt _ hn, ?_⟩
    rw [rotCfg_mod, ← rotCfg_add]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + (n - k % n)) % n, Nat.mod_lt _ hn, ?_⟩
    rw [rotCfg_mod, rotCfg_add, ← rotCfg_mod]
    have hmod : (k + (j + (n - k % n))) % n = j := by
      have hk' := Nat.mod_lt k hn
      have hdiv := Nat.div_add_mod k n
      have h1 : k + (j + (n - k % n)) = j + (n * (k / n) + n) := by omega
      rw [h1, show n * (k / n) + n = n * (k / n + 1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hmod]

private lemma orbit_card_mul_stab_card {n : ℕ} (hn : 0 < n) {c : Config} (hc : c ∈ configs n) :
    (orbit n c).card * (stab n c).card = n := by
  have hfib : (Finset.range n).card =
      ∑ x ∈ orbit n c, ((Finset.range n).filter (fun j => rotCfg n j c = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun j hj => Finset.mem_image_of_mem _ hj)
  rw [Finset.card_range] at hfib
  have hconst : ∀ x ∈ orbit n c,
      ((Finset.range n).filter (fun j => rotCfg n j c = x)).card = (stab n c).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine Finset.card_bij (fun j _ => (j + (n - k)) % n) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, stab] at hj ⊢
      refine ⟨Nat.mod_lt _ hn, ?_⟩
      rw [rotCfg_mod]
      have h1 : rotCfg n (n - k) (rotCfg n j c) = rotCfg n (n - k) (rotCfg n k c) := by
        rw [hj.2]
      rw [rotCfg_add, rotCfg_add] at h1
      have h2 : k + (n - k) = n := by omega
      rw [h2] at h1
      have h3 : rotCfg n n c = c := by
        rw [← rotCfg_mod, Nat.mod_self, rotCfg_zero hc]
      exact h1.trans h3
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      have hmod : ∀ a < n, ((a + (n - k)) % n + k) % n = a := by
        intro a ha
        rw [Nat.mod_add_mod, show a + (n - k) + k = a + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      rw [← hmod j1 hj1.1, ← hmod j2 hj2.1, heq]
    · intro s hs
      simp only [stab, Finset.mem_filter, Finset.mem_range] at hs
      refine ⟨(s + k) % n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hn, ?_⟩
        rw [rotCfg_mod, ← rotCfg_add, hs.2]
      · rw [Nat.mod_add_mod, show s + k + (n - k) = s + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hfib
  exact hfib.symm

private lemma stab_card_eq_of_mem_orbit {n : ℕ} (hn : 0 < n) {c c' : Config}
    (hc : c ∈ configs n) (hmem : c' ∈ orbit n c) :
    (stab n c').card = (stab n c).card := by
  have hc' := orbit_subset_configs hn hc hmem
  have h1 := orbit_card_mul_stab_card hn hc
  have h2 := orbit_card_mul_stab_card hn hc'
  rw [orbit_eq_of_mem hn hc hmem] at h2
  have hpos : 0 < (orbit n c).card := Finset.card_pos.mpr ⟨c, mem_orbit_self hn hc⟩
  exact Nat.eq_of_mul_eq_mul_left hpos (h2.trans h1.symm)

private lemma burnside (n : ℕ) (hn : 0 < n) :
    n * ((configs n).image (orbit n)).card =
      ∑ j ∈ Finset.range n, ((configs n).filter (fun c => rotCfg n j c = c)).card := by
  set O := (configs n).image (orbit n)
  have hpart : O.biUnion id = configs n := by
    ext c
    simp only [Finset.mem_biUnion, id, O, Finset.mem_image]
    constructor
    · rintro ⟨o, ⟨c0, hc0, rfl⟩, hc⟩
      exact orbit_subset_configs hn hc0 hc
    · intro hc
      exact ⟨orbit n c, ⟨c, hc, rfl⟩, mem_orbit_self hn hc⟩
  have hdisj : (O : Set (Finset Config)).PairwiseDisjoint id := by
    intro o1 ho1 o2 ho2 hne
    rw [Finset.mem_coe] at ho1 ho2
    rcases Finset.mem_image.mp ho1 with ⟨c1, hc1, rfl⟩
    rcases Finset.mem_image.mp ho2 with ⟨c2, hc2, rfl⟩
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    rw [← orbit_eq_of_mem hn hc1 hx1, orbit_eq_of_mem hn hc2 hx2]
  have hsum1 : ∑ c ∈ configs n, (stab n c).card = n * O.card := by
    rw [← hpart, Finset.sum_biUnion hdisj]
    have hterm : ∀ o ∈ O, ∑ c ∈ id o, (stab n c).card = n := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨c0, hc0, rfl⟩
      have hcon : ∀ c ∈ orbit n c0, (stab n c).card = (stab n c0).card :=
        fun c hc => stab_card_eq_of_mem_orbit hn hc0 hc
      simp only [id]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      exact orbit_card_mul_stab_card hn hc0
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have hsum2 : ∑ c ∈ configs n, (stab n c).card =
      ∑ j ∈ Finset.range n, ((configs n).filter (fun c => rotCfg n j c = c)).card := by
    simp only [stab, Finset.card_filter]
    exact Finset.sum_comm
  linarith

private lemma card_diagonals_mul_two (n : ℕ) (hn : 2 < n) :
    2 * (diagonals n).card = n * (n - 3) := by
  have h1 : (diagonals n).card =
      ∑ a ∈ Finset.range n, ((Finset.range n).filter (fun b => a + 1 < b ∧ b + 1 < n + a)).card := by
    rw [diagonals, Finset.card_filter, Finset.sum_product]
    congr 1; ext a; rw [Finset.card_filter]
  rw [h1]
  have h0 : ((Finset.range n).filter (fun b => 0 + 1 < b ∧ b + 1 < n + 0)).card = n - 3 := by
    have heq : (Finset.range n).filter (fun b => 0 + 1 < b ∧ b + 1 < n + 0) =
        Finset.Ico 2 (n - 1) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [heq, Nat.card_Ico]; omega
  have hpos : ∀ a ∈ Finset.Ico 1 n,
      ((Finset.range n).filter (fun b => a + 1 < b ∧ b + 1 < n + a)).card = n - 2 - a := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have heq : (Finset.range n).filter (fun b => a + 1 < b ∧ b + 1 < n + a) =
        Finset.Ico (a + 2) n := by
      ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [heq, Nat.card_Ico]; omega
  have hsplit : ∑ a ∈ Finset.range n,
      ((Finset.range n).filter (fun b => a + 1 < b ∧ b + 1 < n + a)).card =
      (n - 3) + ∑ a ∈ Finset.Ico 1 n, (n - 2 - a) := by
    set g : ℕ → ℕ := fun a => ((Finset.range n).filter (fun b => a + 1 < b ∧ b + 1 < n + a)).card
    change ∑ a ∈ Finset.range n, g a = (n - 3) + ∑ a ∈ Finset.Ico 1 n, (n - 2 - a)
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < n by omega)]
    rw [show g 0 = n - 3 from h0]
    congr 1
    exact Finset.sum_congr rfl (fun a ha => hpos a ha)
  rw [hsplit]
  have hsum : 2 * ∑ a ∈ Finset.Ico 1 n, (n - 2 - a) = (n - 3) * (n - 2) := by
    have hshift : ∑ a ∈ Finset.Ico 1 n, (n - 2 - a) = ∑ k ∈ Finset.range (n - 2), k := by
      rcases Nat.exists_eq_add_of_le (show 3 ≤ n by omega) with ⟨m, rfl⟩
      have heq1 : Finset.Ico 1 (3 + m) = (Finset.range (m + 2)).image (· + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [heq1, Finset.sum_image (fun _ _ _ _ h => by omega)]
      have : ∀ x ∈ Finset.range (m + 2), 3 + m - 2 - (x + 1) = m - x := fun x _ => by omega
      rw [Finset.sum_congr rfl this]
      have hlast : ∑ x ∈ Finset.range (m + 2), (m - x) = ∑ x ∈ Finset.range (m + 1), (m - x) := by
        rw [Finset.sum_range_succ]; simp
      rw [hlast, show 3 + m - 2 = m + 1 by omega]
      exact Finset.sum_range_reflect (fun k => k) (m + 1)
    rw [hshift]
    have htri := Finset.sum_range_id_mul_two (n - 2)
    have : n - 2 - 1 = n - 3 := by omega
    rw [this] at htri
    linarith
  have : 2 * (n - 3) + (n - 3) * (n - 2) = n * (n - 3) := by
    zify [show 3 ≤ n by omega, show 2 ≤ n by omega]; ring
  linarith

private lemma biUnion_pair_endpoints (a b : Diag) :
    (({a, b} : Finset Diag).biUnion fun d => ({d.1, d.2} : Finset ℕ)) = {a.1, a.2} ∪ {b.1, b.2} := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, rfl | rfl, hx⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨b, Or.inr rfl, hx⟩

private lemma card_crossPairs (n : ℕ) : (crossPairs n).card = n.choose 4 := by
  have hcr4 : ((Finset.range n).powersetCard 4).card = n.choose 4 := by
    rw [Finset.card_powersetCard, Finset.card_range]
  rw [← hcr4]
  refine Finset.card_bij
    (fun ds _ => ds.biUnion fun d => ({d.1, d.2} : Finset ℕ)) ?_ ?_ ?_
  · intro ds hds
    simp only [crossPairs, Finset.mem_filter, Finset.mem_powersetCard] at hds
    rcases hds with ⟨⟨hsub, hcard⟩, a, ha, b, hb, hcr⟩
    have hne : a ≠ b := by
      intro heq; subst heq; rcases hcr with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
    have hpair : ds = {a, b} :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (by rw [hcard, Finset.card_pair hne])).symm
    rw [hpair, biUnion_pair_endpoints, Finset.mem_powersetCard]
    have ha' := mem_diagonals_iff.mp (hsub ha)
    have hb' := mem_diagonals_iff.mp (hsub hb)
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      rcases hx with (rfl | rfl) | (rfl | rfl) <;> omega
    · rcases hcr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hset : ({a.1, a.2} : Finset ℕ) ∪ {b.1, b.2} = {a.1, b.1, a.2, b.2} := by
          ext; simp; tauto
        rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
      · have hset : ({a.1, a.2} : Finset ℕ) ∪ {b.1, b.2} = {b.1, a.1, b.2, a.2} := by
          ext; simp; tauto
        rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
  · intro ds1 h1 ds2 h2 heq
    simp only [crossPairs, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    rcases h1 with ⟨⟨_, hcard1⟩, a1, ha1, b1, hb1, hcr1⟩
    rcases h2 with ⟨⟨_, hcard2⟩, a2, ha2, b2, hb2, hcr2⟩
    have hne1 : a1 ≠ b1 := fun h => by subst h; simp [crosses] at hcr1
    have hne2 : a2 ≠ b2 := fun h => by subst h; simp [crosses] at hcr2
    have hp1 : ds1 = {a1, b1} :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by rw [hcard1, Finset.card_pair hne1])).symm
    have hp2 : ds2 = {a2, b2} :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
        (by rw [hcard2, Finset.card_pair hne2])).symm
    have hord : ∀ (a b c d : Diag),
        a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2 →
        c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2 →
        ({a.1, a.2} : Finset ℕ) ∪ {b.1, b.2} = {c.1, c.2} ∪ {d.1, d.2} →
        ({a, b} : Finset Diag) = {c, d} := by
      intro a b c d hab hcd hset
      have h1s : ({a.1, a.2} : Finset ℕ) ∪ {b.1, b.2} = {a.1, b.1, a.2, b.2} := by
        ext; simp; tauto
      have h2s : ({c.1, c.2} : Finset ℕ) ∪ {d.1, d.2} = {c.1, d.1, c.2, d.2} := by
        ext; simp; tauto
      rw [h1s, h2s] at hset
      have hmem : ∀ x, (x = a.1 ∨ x = b.1 ∨ x = a.2 ∨ x = b.2) ↔
          (x = c.1 ∨ x = d.1 ∨ x = c.2 ∨ x = d.2) := by
        intro x; simpa using Finset.ext_iff.mp hset x
      have ha1' := (hmem a.1).mp (Or.inl rfl)
      have hb1' := (hmem b.1).mp (Or.inr (Or.inl rfl))
      have ha2' := (hmem a.2).mp (Or.inr (Or.inr (Or.inl rfl)))
      have hb2' := (hmem b.2).mp (Or.inr (Or.inr (Or.inr rfl)))
      have hc1' := (hmem c.1).mpr (Or.inl rfl)
      have hd1' := (hmem d.1).mpr (Or.inr (Or.inl rfl))
      have hc2' := (hmem c.2).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hd2' := (hmem d.2).mpr (Or.inr (Or.inr (Or.inr rfl)))
      have hcoords : a.1 = c.1 ∧ b.1 = d.1 ∧ a.2 = c.2 ∧ b.2 = d.2 := by omega
      rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩; rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
      simp only at hcoords
      rcases hcoords with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    rw [hp1, hp2] at heq ⊢
    rw [biUnion_pair_endpoints, biUnion_pair_endpoints] at heq
    rcases hcr1 with hcr1 | hcr1 <;> rcases hcr2 with hcr2 | hcr2
    · exact hord a1 b1 a2 b2 hcr1 hcr2 heq
    · rw [Finset.pair_comm a2 b2]
      exact hord a1 b1 b2 a2 hcr1 hcr2 (by rw [heq, Finset.union_comm])
    · rw [Finset.pair_comm a1 b1]
      exact hord b1 a1 a2 b2 hcr1 hcr2 (by rw [← heq, Finset.union_comm])
    · rw [Finset.pair_comm a1 b1, Finset.pair_comm a2 b2]
      exact hord b1 a1 b2 a2 hcr1 hcr2 (by rw [Finset.union_comm, heq, Finset.union_comm])
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases hs with ⟨hsub, hcard⟩
    set L := s.sort (· ≤ ·)
    have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
    have hsort : L.Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
    have hnodup : L.Nodup := Finset.sort_nodup s (· ≤ ·)
    match hL : L with
    | [u, v, w, z] =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true] at hnodup
      have hL' : s.sort (· ≤ ·) = [u, v, w, z] := hL
      have hu : u ∈ s := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL']; simp)
      have hv : v ∈ s := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL']; simp)
      have hw : w ∈ s := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL']; simp)
      have hz : z ∈ s := (Finset.mem_sort (· ≤ ·)).mp (by rw [hL']; simp)
      have hun := Finset.mem_range.mp (hsub hu)
      have hvn := Finset.mem_range.mp (hsub hv)
      have hwn := Finset.mem_range.mp (hsub hw)
      have hzn := Finset.mem_range.mp (hsub hz)
      have h1 : (u, w) ∈ diagonals n :=
        mem_diagonals_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have h2 : (v, z) ∈ diagonals n :=
        mem_diagonals_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
      have hne : (u, w) ≠ (v, z) := by intro h; simp at h; omega
      refine ⟨{(u, w), (v, z)}, ?_, ?_⟩
      · simp only [crossPairs, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_pair hne⟩, (u, w), by simp, (v, z), by simp,
          Or.inl ⟨by omega, by omega, by omega⟩⟩
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [biUnion_pair_endpoints]
        ext x
        rw [← Finset.mem_sort (· ≤ ·) (s := s), hL']
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_cons, List.not_mem_nil, or_false]
        tauto
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen
    | [_, _, _] => simp at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma card_configs_mul_four (n : ℕ) (hn : 4 < n) :
    4 * (configs n).card = n * (n - 3) * (n - 4) * (n + 1) := by
  have hcfg : (configs n).card = 3 * (nonCrossPairs n).card := by
    have hbi : configs n = (nonCrossPairs n).biUnion
        (fun ds => insert (ds, none) (ds.image fun d => (ds, some d))) := by
      ext ⟨ds, m⟩
      rw [mem_configs_iff]
      simp only [nonCrossPairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl | ⟨d, hd, rfl⟩⟩
        · exact ⟨ds, ⟨h1, h2⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨ds, ⟨h1, h2⟩, Or.inr ⟨d, hd, rfl, rfl⟩⟩
      · rintro ⟨ds', ⟨h1, h2⟩, ⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩⟩
        · exact ⟨⟨h1, h2⟩, Or.inl rfl⟩
        · exact ⟨⟨h1, h2⟩, Or.inr ⟨d, hd, rfl⟩⟩
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ ds ∈ nonCrossPairs n,
          (insert (ds, (none : Option Diag)) (ds.image fun d => (ds, some d))).card = 3 := by
        intro ds hds
        have hc2 : ds.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hds).1).2
        rw [Finset.card_insert_of_notMem,
          Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), hc2]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    · intro ds1 _ ds2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      apply hne
      have heq1 : c.1 = ds1 := by
        simp only [Finset.mem_insert, Finset.mem_image] at hc1
        rcases hc1 with rfl | ⟨d, _, rfl⟩ <;> rfl
      have heq2 : c.1 = ds2 := by
        simp only [Finset.mem_insert, Finset.mem_image] at hc2
        rcases hc2 with rfl | ⟨d, _, rfl⟩ <;> rfl
      exact heq1.symm.trans heq2
  have hsplit : (nonCrossPairs n).card + (crossPairs n).card = ((diagonals n).powersetCard 2).card := by
    have hdisj : Disjoint (nonCrossPairs n) (crossPairs n) := by
      rw [Finset.disjoint_left]
      intro ds h1 h2
      simp only [nonCrossPairs, crossPairs, Finset.mem_filter] at h1 h2
      rcases h2.2 with ⟨a, ha, b, hb, hcr⟩
      exact h1.2 a ha b hb hcr
    have hunion : nonCrossPairs n ∪ crossPairs n = (diagonals n).powersetCard 2 := by
      ext ds
      simp only [Finset.mem_union, nonCrossPairs, crossPairs, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hc : ∃ a ∈ ds, ∃ b ∈ ds, crosses a b
        · exact Or.inr ⟨h, hc⟩
        · push Not at hc; exact Or.inl ⟨h, hc⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [Finset.card_powersetCard, card_crossPairs] at hsplit
  have hD := card_diagonals_mul_two n (by omega)
  have hc2 : 2 * (diagonals n).card.choose 2 = (diagonals n).card * ((diagonals n).card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact Nat.even_mul_pred_self _ |>.two_dvd
  have hc4 : 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 4 ≤ n by omega)
    have h2 : n.factorial = n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by
      rcases Nat.exists_eq_add_of_le (show 4 ≤ n by omega) with ⟨m, rfl⟩
      simp only [show 4 + m - 1 = 3 + m by omega, show 4 + m - 2 = 2 + m by omega,
        show 4 + m - 3 = 1 + m by omega, show 4 + m - 4 = m by omega]
      rw [show 4 + m = (3 + m) + 1 by omega, Nat.factorial_succ,
        show 3 + m = (2 + m) + 1 by omega, Nat.factorial_succ,
        show 2 + m = (1 + m) + 1 by omega, Nat.factorial_succ,
        show 1 + m = m + 1 by omega, Nat.factorial_succ]
      ring
    rw [h2, show (4 : ℕ).factorial = 24 by decide] at h1
    have hpos : 0 < (n - 4).factorial := Nat.factorial_pos _
    have h3 : 24 * n.choose 4 * (n - 4).factorial =
        n * (n - 1) * (n - 2) * (n - 3) * (n - 4).factorial := by linarith
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  have hDpos : 1 ≤ (diagonals n).card := by
    have h5 : 5 ≤ n := by omega
    have h2 : 2 ≤ n - 3 := by omega
    have hmul : 5 * 2 ≤ n * (n - 3) := Nat.mul_le_mul h5 h2
    omega
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, hDpos] at hcfg hsplit hD hc2 hc4 ⊢
  nlinarith

private lemma rotate_eq_self_iff {n j : ℕ} (hj0 : 0 < j) (hjn : j < n)
    {d : Diag} (hd : d ∈ diagonals n) :
    rotate n j d = d ↔ 2 * j = n ∧ d.2 = d.1 + j := by
  rcases d with ⟨a, b⟩
  rw [mem_diagonals_iff] at hd
  dsimp only at hd
  simp only [rotate, Prod.mk.injEq]
  constructor
  · intro ⟨hmin, hmax⟩
    have ha_ne : (a + j) % n ≠ a := by
      by_cases h : a + j < n
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hpair : (a + j) % n = b ∧ (b + j) % n = a := by
      by_cases hle : (a + j) % n ≤ (b + j) % n
      · rw [min_eq_left hle] at hmin; exact absurd hmin ha_ne
      · rw [min_eq_right (le_of_not_ge hle)] at hmin
        rw [max_eq_left (le_of_not_ge hle)] at hmax
        exact ⟨hmax, hmin⟩
    have hab : a + j = b := by
      have hp1 := hpair.1
      by_cases h : a + j < n
      · rw [Nat.mod_eq_of_lt h] at hp1; exact hp1
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hp1; omega
    have h2j : b + j = a + n := by
      have hp2 := hpair.2
      by_cases h : b + j < n
      · rw [Nat.mod_eq_of_lt h] at hp2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hp2; omega
    omega
  · rintro ⟨h2j, rfl⟩
    have h1 : (a + j) % n = a + j := Nat.mod_eq_of_lt (by omega)
    have h2 : (a + j + j) % n = a := by
      rw [show a + j + j = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    exact ⟨min_eq_right (by omega), max_eq_left (by omega)⟩

private lemma diameters_cross {n k : ℕ} (h2k : 2 * k = n)
    {d1 d2 : Diag} (h1 : d1 ∈ diagonals n) (h2 : d2 ∈ diagonals n)
    (hd1 : d1.2 = d1.1 + k) (hd2 : d2.2 = d2.1 + k) (hne : d1 ≠ d2) :
    crosses d1 d2 := by
  rcases d1 with ⟨a1, b1⟩; rcases d2 with ⟨a2, b2⟩
  rw [mem_diagonals_iff] at h1 h2
  dsimp only at h1 h2 hd1 hd2
  have ha : a1 ≠ a2 := fun h => hne (by ext <;> simp [h, hd1, hd2])
  simp only [crosses]
  omega

private lemma rotate_diameter_is_diameter {n j k : ℕ} (h2k : 2 * k = n)
    {d : Diag} (hd : d ∈ diagonals n) (hdiam : d.2 = d.1 + k) :
    (rotate n j d).2 = (rotate n j d).1 + k := by
  rcases d with ⟨a, b⟩
  rw [mem_diagonals_iff] at hd
  dsimp only at hd hdiam
  subst hdiam
  simp only [rotate]
  set x := (a + j) % n
  have hx : x < n := Nat.mod_lt _ (by omega)
  have hy : (a + k + j) % n = (x + k) % n := by
    rw [show a + k + j = (a + j) + k by omega]
    exact (Nat.mod_add_mod (a + j) n k).symm
  rw [hy]
  by_cases hlt : x + k < n
  · rw [Nat.mod_eq_of_lt hlt, min_eq_left (by omega), max_eq_right (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      min_eq_right (by omega), max_eq_left (by omega)]
    omega

private lemma fixed_forces_half {n j : ℕ} (hn : 4 < n) (hj0 : 0 < j) (hjn : j < n)
    {c : Config} (hc : c ∈ configs n) (hfix : rotCfg n j c = c) :
    2 * j = n ∧ c.2 = none ∧ ∀ d ∈ c.1, rotate n j d ≠ d := by
  rw [mem_configs_iff] at hc
  rcases hc with ⟨⟨hds, hnc⟩, hm⟩
  rw [Finset.mem_powersetCard] at hds
  rcases Finset.card_eq_two.mp hds.2 with ⟨d1, d2, hne, hpair⟩
  have hd1 : d1 ∈ diagonals n := hds.1 (by rw [hpair]; simp)
  have hd2 : d2 ∈ diagonals n := hds.1 (by rw [hpair]; simp)
  have hmap : c.1.image (rotate n j) = c.1 := congrArg Prod.fst hfix
  have hnotfix : ∀ d ∈ c.1, rotate n j d ≠ d := by
    intro d hd hfd
    have h12 : rotate n j d1 = d1 ∧ rotate n j d2 = d2 := by
      have hmem1 : rotate n j d1 ∈ c.1 := by
        rw [← hmap]; exact Finset.mem_image_of_mem _ (by rw [hpair]; simp)
      have hmem2 : rotate n j d2 ∈ c.1 := by
        rw [← hmap]; exact Finset.mem_image_of_mem _ (by rw [hpair]; simp)
      have hinj := rotate_injOn j (by omega) hd1 hd2
      rw [hpair] at hd hmem1 hmem2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd hmem1 hmem2
      rcases hd with rfl | rfl
      · rcases hmem2 with h21 | h22
        · exact absurd (hinj (hfd.trans h21.symm)) hne
        · exact ⟨hfd, h22⟩
      · rcases hmem1 with h11 | h12'
        · exact ⟨h11, hfd⟩
        · exact absurd (hinj (h12'.trans hfd.symm)) hne
    have hf1 := (rotate_eq_self_iff hj0 hjn hd1).mp h12.1
    have hf2 := (rotate_eq_self_iff hj0 hjn hd2).mp h12.2
    exact hnc d1 (by rw [hpair]; simp) d2 (by rw [hpair]; simp)
      (diameters_cross hf1.1 hd1 hd2 hf1.2 hf2.2 hne)
  have hswap1 : rotate n j d1 = d2 := by
    have hmem : rotate n j d1 ∈ c.1 := by
      rw [← hmap]; exact Finset.mem_image_of_mem _ (by rw [hpair]; simp)
    rw [hpair] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (hnotfix d1 (by rw [hpair]; simp))
  have hswap2 : rotate n j d2 = d1 := by
    have hmem : rotate n j d2 ∈ c.1 := by
      rw [← hmap]; exact Finset.mem_image_of_mem _ (by rw [hpair]; simp)
    rw [hpair] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_right (hnotfix d2 (by rw [hpair]; simp))
  have hnone : c.2 = none := by
    rcases hm with hnone | ⟨d, hd, hsome⟩
    · exact hnone
    · have h2 : c.2.map (rotate n j) = c.2 := congrArg Prod.snd hfix
      rw [hsome] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      exact absurd h2 (hnotfix d hd)
  have h2j : 2 * j = n := by
    have hrot2 : rotate n ((j + j) % n) d1 = d1 := by
      rw [rotate_mod, ← rotate_add, hswap1, hswap2]
    by_cases h0 : (j + j) % n = 0
    · by_cases hlt : j + j < n
      · rw [Nat.mod_eq_of_lt hlt] at h0; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
    · have hpos : 0 < (j + j) % n := by omega
      have hlt : (j + j) % n < n := Nat.mod_lt (j + j) (by omega)
      have hf := (rotate_eq_self_iff hpos hlt hd1).mp hrot2
      have hd2diam : d2.2 = d2.1 + (j + j) % n := by
        rw [← hswap1]
        exact rotate_diameter_is_diameter hf.1 hd1 hf.2
      exact absurd (diameters_cross hf.1 hd1 hd2 hf.2 hd2diam hne)
        (hnc d1 (by rw [hpair]; simp) d2 (by rw [hpair]; simp))
  exact ⟨h2j, hnone, hnotfix⟩

private lemma non_diameter_not_crosses_half {k : ℕ} {d : Diag}
    (hd : d ∈ diagonals (2 * k)) (hnd : d.2 ≠ d.1 + k) :
    ¬crosses d (rotate (2 * k) k d) := by
  rcases d with ⟨a, b⟩
  rw [mem_diagonals_iff] at hd
  dsimp only at hd hnd
  simp only [rotate, crosses]
  by_cases ha : a + k < 2 * k <;> by_cases hb : b + k < 2 * k
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      min_eq_left (by omega), max_eq_right (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hle : a + k ≤ b + k - 2 * k
    · rw [min_eq_left hle, max_eq_right hle]; omega
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]; omega
  · omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      min_eq_left (by omega), max_eq_right (by omega)]
    omega

private lemma card_fixed_half (k : ℕ) (hk : 2 < k) :
    ((configs (2 * k)).filter (fun c => rotCfg (2 * k) k c = c)).card = k * (k - 2) := by
  set S := (diagonals (2 * k)).filter (fun d => d.2 ≠ d.1 + k)
  set F := (configs (2 * k)).filter (fun c => rotCfg (2 * k) k c = c)
  have hS_card : S.card = 2 * k * (k - 2) := by
    set D := (diagonals (2 * k)).filter (fun d => d.2 = d.1 + k)
    have hD_card : D.card = k := by
      have hbij : D = (Finset.range k).image (fun a => (a, a + k)) := by
        ext ⟨a, b⟩
        simp only [D, Finset.mem_filter, mem_diagonals_iff, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, _, _⟩, rfl⟩; exact ⟨a, by omega, rfl, rfl⟩
        · rintro ⟨a', ha', rfl, rfl⟩; exact ⟨⟨by omega, by omega, by omega, by omega⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
    have hdisj : Disjoint S D := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp [S, D] at h1 h2; exact h1.2 h2.2
    have hunion : S ∪ D = diagonals (2 * k) := by
      ext d; simp only [Finset.mem_union, S, D, Finset.mem_filter]; tauto
    have htot := card_diagonals_mul_two (2 * k) (by omega)
    have hsum : S.card + D.card = (diagonals (2 * k)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    zify [show 2 ≤ k by omega, show 3 ≤ 2 * k by omega] at htot hsum hD_card ⊢
    linarith
  have hmap : ∀ d ∈ S, (({d, rotate (2 * k) k d} : Finset Diag), (none : Option Diag)) ∈ F := by
    intro d hd
    simp only [S, Finset.mem_filter] at hd
    have hrot_mem : rotate (2 * k) k d ∈ diagonals (2 * k) := rotate_mem_diagonals k hd.1
    have hne : d ≠ rotate (2 * k) k d := by
      intro heq
      exact hd.2 ((rotate_eq_self_iff (by omega) (by omega) hd.1).mp heq.symm).2
    have hnc : ¬crosses d (rotate (2 * k) k d) := non_diameter_not_crosses_half hd.1 hd.2
    have hinv : rotate (2 * k) k (rotate (2 * k) k d) = d := by
      rw [rotate_add, ← rotate_mod, show k + k = 2 * k by omega, Nat.mod_self, rotate_zero hd.1]
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [mem_configs_iff]
      refine ⟨⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩, Or.inl rfl⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hd.1
        · exact hrot_mem
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp [crosses]
        · exact hnc
        · exact fun h => hnc (crosses_symm.mp h)
        · simp [crosses]
    · simp only [rotCfg, Option.map_none, Finset.image_insert, Finset.image_singleton, hinv,
        Finset.pair_comm]
  have hfib : S.card = ∑ c ∈ F, (S.filter (fun d => (({d, rotate (2 * k) k d} : Finset Diag), none) = c)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have htwo : ∀ c ∈ F, (S.filter (fun d => (({d, rotate (2 * k) k d} : Finset Diag), none) = c)).card = 2 := by
    intro c hc
    simp only [F, Finset.mem_filter] at hc
    have ⟨_, hnone, hnotfix⟩ := fixed_forces_half (by omega) (by omega) (by omega) hc.1 hc.2
    rw [mem_configs_iff] at hc
    rcases hc with ⟨⟨⟨hds, _⟩, _⟩, hfix⟩
    rw [Finset.mem_powersetCard] at hds
    rcases Finset.card_eq_two.mp hds.2 with ⟨d1, d2, hne, hpair⟩
    have hd1 : d1 ∈ diagonals (2 * k) := hds.1 (by rw [hpair]; simp)
    have hd2 : d2 ∈ diagonals (2 * k) := hds.1 (by rw [hpair]; simp)
    have hm1 : rotate (2 * k) k d1 = d2 := by
      have hm : rotate (2 * k) k d1 ∈ c.1 := by
        rw [← congrArg Prod.fst hfix]; exact Finset.mem_image_of_mem _ (by rw [hpair]; simp)
      rw [hpair] at hm; simp at hm
      exact hm.resolve_left (hnotfix d1 (by rw [hpair]; simp))
    have hm2 : rotate (2 * k) k d2 = d1 := by
      rw [← hm1, rotate_add, ← rotate_mod, show k + k = 2 * k by omega, Nat.mod_self, rotate_zero hd1]
    have hfilt : S.filter (fun d => (({d, rotate (2 * k) k d} : Finset Diag), none) = c) = {d1, d2} := by
      ext d
      simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        have h1' : ({d, rotate (2 * k) k d} : Finset Diag) = c.1 := congrArg Prod.fst h1
        have hmem : d ∈ c.1 := by rw [← h1']; simp
        rw [hpair] at hmem; simpa using hmem
      · rintro (heq | heq)
        · rw [heq]
          refine ⟨⟨hd1, fun h => hnotfix d1 (by rw [hpair]; simp)
            ((rotate_eq_self_iff (by omega) (by omega) hd1).mpr ⟨rfl, h⟩)⟩, ?_⟩
          exact Prod.ext (by rw [hm1, hpair]) hnone.symm
        · rw [heq]
          refine ⟨⟨hd2, fun h => hnotfix d2 (by rw [hpair]; simp)
            ((rotate_eq_self_iff (by omega) (by omega) hd2).mpr ⟨rfl, h⟩)⟩, ?_⟩
          exact Prod.ext (by rw [hm2, hpair, Finset.pair_comm]) hnone.symm
    rw [hfilt, Finset.card_pair hne]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hfib
  have h2 : 2 * F.card = 2 * (k * (k - 2)) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

theorem main_proof : ∀ n : ℕ, 4 < n → 8 * count n =
    ((n : ℤ) - 4) * (2 * (n : ℤ) ^ 2 - 4 * n - 5 + (-1 : ℤ) ^ n) := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hburn := burnside n hn0
  have hcfg := card_configs_mul_four n hn
  have hfix0 : ((configs n).filter (fun c => rotCfg n 0 c = c)).card = (configs n).card := by
    rw [Finset.filter_true_of_mem (fun c hc => rotCfg_zero hc)]
  have hsum : ∑ j ∈ Finset.range n, ((configs n).filter (fun c => rotCfg n j c = c)).card =
      (configs n).card + ∑ j ∈ Finset.Ico 1 n, ((configs n).filter (fun c => rotCfg n j c = c)).card := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn0, hfix0]
  rw [hsum] at hburn
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k] at hn hn0 hburn hcfg ⊢
    have hk : 2 < k := by omega
    have hrest : ∑ j ∈ Finset.Ico 1 (2 * k),
        ((configs (2 * k)).filter (fun c => rotCfg (2 * k) j c = c)).card = k * (k - 2) := by
      rw [Finset.sum_eq_single k]
      · exact card_fixed_half k hk
      · intro j hj hjk
        rw [Finset.mem_Ico] at hj
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc hfix
        have := (fixed_forces_half hn (by omega) hj.2 hc hfix).1
        omega
      · intro hnk; exfalso; apply hnk; rw [Finset.mem_Ico]; omega
    rw [hrest] at hburn
    have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow]
    change 8 * (((configs (2 * k)).image (orbit (2 * k))).card : ℤ) = _
    have hz : ((2 * k : ℕ) : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hz
    zify [show 2 ≤ k by omega, show 3 ≤ 2 * k by omega, show 4 ≤ 2 * k by omega] at hburn hcfg ⊢
    linear_combination 8 * hburn + 2 * hcfg
  · have hrest : ∑ j ∈ Finset.Ico 1 (2 * k + 1),
        ((configs (2 * k + 1)).filter (fun c => rotCfg (2 * k + 1) j c = c)).card = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc hfix
      have := (fixed_forces_half hn (by omega) hj.2 hc hfix).1
      omega
    rw [hrest, add_zero] at hburn
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow]
    change 8 * (((configs (2 * k + 1)).image (orbit (2 * k + 1))).card : ℤ) = _
    have hz : ((2 * k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hz
    zify [show 3 ≤ 2 * k + 1 by omega, show 4 ≤ 2 * k + 1 by omega] at hburn hcfg ⊢
    linear_combination 8 * hburn + 2 * hcfg

end OMA.A295622

theorem OMA.solution : type_of% @OMA.S_oeis_a295622.main :=
  OMA.A295622.main_proof
