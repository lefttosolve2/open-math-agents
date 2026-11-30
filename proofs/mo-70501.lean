import OMAStatements.S_mo_70501

namespace OMA.Mo70501

open OMA.S_mo_70501

private lemma isHistoric_symm {u v : ℕ} {T : Finset ℕ} (h : IsHistoric u v T) :
    IsHistoric v u T := by
  rcases h with ⟨x, y, z, hxy, hyz, hT, hd⟩
  exact ⟨x, y, z, hxy, hyz, hT, hd.trans (Finset.pair_comm u v)⟩

private lemma case_eq {u : ℕ} (hu : 0 < u) :
    ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (Finset ℕ),
      (∀ T ∈ P, IsHistoric u u T) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      P.biUnion id = Finset.range (n + 1) := by
  let f : ℕ → Finset ℕ := fun r => {r, r + u, r + 2 * u}
  refine ⟨3 * u - 1, by omega, (Finset.range u).image f, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨r, _, rfl⟩
    refine ⟨r, r + u, r + 2 * u, by omega, by omega, rfl, ?_⟩
    have h1 : r + 2 * u - (r + u) = u := by omega
    have h2 : r + u - r = u := by omega
    rw [h1, h2]
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp hT₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨r₂, hr₂, rfl⟩
    have hr₁' : r₁ < u := Finset.mem_range.mp hr₁
    have hr₂' : r₂ < u := Finset.mem_range.mp hr₂
    have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
    change Disjoint (f r₁) (f r₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
    omega
  · ext m
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, id_eq]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hm⟩
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · intro hm
      by_cases h1 : m < u
      · exact ⟨f m, ⟨m, h1, rfl⟩, by simp [f]⟩
      · by_cases h2 : m < 2 * u
        · refine ⟨f (m - u), ⟨m - u, by omega, rfl⟩, ?_⟩
          simp only [f, Finset.mem_insert, Finset.mem_singleton]
          omega
        · refine ⟨f (m - 2 * u), ⟨m - 2 * u, by omega, rfl⟩, ?_⟩
          simp only [f, Finset.mem_insert, Finset.mem_singleton]
          omega

section MainCase

variable {u v : ℕ}

private def shift (u v : ℕ) (s : Finset (Fin (u + v))) : Finset (Fin (u + v)) :=
  Finset.univ.filter (fun k : Fin (u + v) =>
    if h : k.1 + 1 < u + v then (⟨k.1 + 1, h⟩ : Fin (u + v)) ∈ s else False)

private lemma mem_shift {s : Finset (Fin (u + v))} {k : Fin (u + v)} :
    k ∈ shift u v s ↔ ∃ h : k.1 + 1 < u + v, (⟨k.1 + 1, h⟩ : Fin (u + v)) ∈ s := by
  simp only [shift, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact ⟨fun hs => ⟨h, hs⟩, fun ⟨_, hs⟩ => hs⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ => h h'⟩

private lemma mem_shift_sub_one {s : Finset (Fin (u + v))} {k : ℕ}
    (hk0 : 0 < k) (hkv : k < u + v) :
    (⟨k - 1, by omega⟩ : Fin (u + v)) ∈ shift u v s ↔ (⟨k, hkv⟩ : Fin (u + v)) ∈ s := by
  rw [mem_shift]
  dsimp only
  constructor
  · rintro ⟨h, hs⟩
    have : (⟨k - 1 + 1, h⟩ : Fin (u + v)) = ⟨k, hkv⟩ := Fin.ext (by dsimp only; omega)
    rwa [← this]
  · intro hs
    refine ⟨by omega, ?_⟩
    have : (⟨k - 1 + 1, by omega⟩ : Fin (u + v)) = ⟨k, hkv⟩ := Fin.ext (by dsimp only; omega)
    rwa [this]

private lemma wm1_not_mem_shift (hu : 0 < u) (s : Finset (Fin (u + v))) :
    (⟨u + v - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s := by
  rw [mem_shift]
  rintro ⟨h, _⟩
  dsimp only at h
  omega

private def stepS (hu : 0 < u) (huv : u < v) (s : Finset (Fin (u + v))) :
    Finset (Fin (u + v)) :=
  if (⟨0, by omega⟩ : Fin (u + v)) ∈ s then
    shift u v s
  else if (⟨u, by omega⟩ : Fin (u + v)) ∈ s then
    insert ⟨v - 1, by omega⟩ (insert ⟨u + v - 1, by omega⟩ (shift u v s))
  else
    insert ⟨u - 1, by omega⟩ (insert ⟨u + v - 1, by omega⟩ (shift u v s))

private def S (hu : 0 < u) (huv : u < v) : ℕ → Finset (Fin (u + v))
  | 0 => ∅
  | x + 1 => stepS hu huv (S hu huv x)

private def tripleAt (hu : 0 < u) (huv : u < v) (x : ℕ) : Finset ℕ :=
  if (⟨0, by omega⟩ : Fin (u + v)) ∈ S hu huv x then
    ∅
  else if (⟨u, by omega⟩ : Fin (u + v)) ∈ S hu huv x then
    {x, x + v, x + (u + v)}
  else
    {x, x + u, x + (u + v)}

private lemma le_of_mem_tripleAt (hu : 0 < u) (huv : u < v) {a y : ℕ}
    (hy : y ∈ tripleAt hu huv a) : y ≤ a + (u + v) := by
  unfold tripleAt at hy
  split_ifs at hy
  · exact absurd hy (Finset.notMem_empty y)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega

private lemma mem_S_iff (hu : 0 < u) (huv : u < v) :
    ∀ (x : ℕ) (k : Fin (u + v)),
      k ∈ S hu huv x ↔ ∃ a < x, x + k.1 ∈ tripleAt hu huv a := by
  intro x
  induction x with
  | zero =>
    intro k
    simp [S]
  | succ x ih =>
    intro k
    have hshift : k ∈ shift u v (S hu huv x) ↔ ∃ a < x, x + 1 + k.1 ∈ tripleAt hu huv a := by
      rw [mem_shift]
      constructor
      · rintro ⟨hk, hmem⟩
        rcases (ih ⟨k.1 + 1, hk⟩).mp hmem with ⟨a, ha, hat⟩
        exact ⟨a, ha, by rwa [show x + 1 + k.1 = x + (k.1 + 1) by omega]⟩
      · rintro ⟨a, ha, hat⟩
        have hle := le_of_mem_tripleAt hu huv hat
        have hk : k.1 + 1 < u + v := by omega
        refine ⟨hk, (ih ⟨k.1 + 1, hk⟩).mpr ⟨a, ha, ?_⟩⟩
        rwa [show x + (k.1 + 1) = x + 1 + k.1 by omega]
    have hsplit : (∃ a < x + 1, x + 1 + k.1 ∈ tripleAt hu huv a) ↔
        (x + 1 + k.1 ∈ tripleAt hu huv x) ∨ (∃ a < x, x + 1 + k.1 ∈ tripleAt hu huv a) := by
      constructor
      · rintro ⟨a, ha, hat⟩
        rcases Nat.lt_succ_iff.mp ha |> lt_or_eq_of_le with hlt | rfl
        · exact Or.inr ⟨a, hlt, hat⟩
        · exact Or.inl hat
      · rintro (hat | ⟨a, ha, hat⟩)
        · exact ⟨x, Nat.lt_succ_self x, hat⟩
        · exact ⟨a, Nat.lt_succ_of_lt ha, hat⟩
    rw [S, stepS, hsplit, ← hshift]
    unfold tripleAt
    split_ifs with h0 huS
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | hs)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inr hs
      · rintro ((h | h | h) | hs)
        · omega
        · exact Or.inl (Fin.ext (by dsimp only; omega))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega)))
        · exact Or.inr (Or.inr hs)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | hs)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inr hs
      · rintro ((h | h | h) | hs)
        · omega
        · exact Or.inl (Fin.ext (by dsimp only; omega))
        · exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega)))
        · exact Or.inr (Or.inr hs)

private def Valid (hu : 0 < u) (_huv : u < v) (s : Finset (Fin (u + v))) : Prop :=
  (⟨0, by omega⟩ : Fin (u + v)) ∉ s → (⟨v, by omega⟩ : Fin (u + v)) ∉ s

private lemma S_valid (hu : 0 < u) (huv : u < v) (x : ℕ) : Valid hu huv (S hu huv x) := by
  intro h0 hv
  rcases (mem_S_iff hu huv x ⟨v, by omega⟩).mp hv with ⟨a, ha, hat⟩
  dsimp only at hat
  unfold tripleAt at hat
  split_ifs at hat with ha0 hau
  · exact Finset.notMem_empty _ hat
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hat
    have hax : a + u = x := by omega
    rcases (mem_S_iff hu huv a ⟨u, by omega⟩).mp hau with ⟨b, hb, hbt⟩
    dsimp only at hbt
    apply h0
    refine (mem_S_iff hu huv x ⟨0, by omega⟩).mpr ⟨b, by omega, ?_⟩
    simpa [← hax] using hbt
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hat
    have hax : a + u = x := by omega
    apply h0
    refine (mem_S_iff hu huv x ⟨0, by omega⟩).mpr ⟨a, ha, ?_⟩
    unfold tripleAt
    rw [if_neg ha0, if_neg hau]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma shift_eq_imp_eq (hu : 0 < u) (_huv : u < v) {s₁ s₂ : Finset (Fin (u + v))}
    (h0 : ((⟨0, by omega⟩ : Fin (u + v)) ∈ s₁) ↔ ((⟨0, by omega⟩ : Fin (u + v)) ∈ s₂))
    (hsh : shift u v s₁ = shift u v s₂) : s₁ = s₂ := by
  ext k
  by_cases hk : k.1 = 0
  · have : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [this]
    exact h0
  · have hmem := mem_shift_sub_one (s := s₁) (k := k.1) (by omega) k.2
    have hmem2 := mem_shift_sub_one (s := s₂) (k := k.1) (by omega) k.2
    rw [hsh] at hmem
    have : (⟨k.1, k.2⟩ : Fin (u + v)) = k := Fin.eta k k.2
    rw [← this]
    exact hmem.symm.trans hmem2

private lemma wm1_mem_stepS (hu : 0 < u) (huv : u < v) (s : Finset (Fin (u + v))) :
    (⟨u + v - 1, by omega⟩ : Fin (u + v)) ∈ stepS hu huv s ↔
      (⟨0, by omega⟩ : Fin (u + v)) ∉ s := by
  unfold stepS
  split_ifs with h0 huS
  · exact ⟨fun h => absurd h (wm1_not_mem_shift hu s), fun h => absurd h0 h⟩
  · simp [h0]
  · simp [h0]

private lemma stepS_inj (hu : 0 < u) (huv : u < v) {s₁ s₂ : Finset (Fin (u + v))}
    (hv₁ : Valid hu huv s₁) (hv₂ : Valid hu huv s₂)
    (heq : stepS hu huv s₁ = stepS hu huv s₂) : s₁ = s₂ := by
  have h0not : ((⟨0, by omega⟩ : Fin (u + v)) ∉ s₁) ↔ ((⟨0, by omega⟩ : Fin (u + v)) ∉ s₂) := by
    rw [← wm1_mem_stepS hu huv s₁, ← wm1_mem_stepS hu huv s₂, heq]
  have h0 : ((⟨0, by omega⟩ : Fin (u + v)) ∈ s₁) ↔ ((⟨0, by omega⟩ : Fin (u + v)) ∈ s₂) :=
    not_iff_not.mp h0not
  by_cases h01 : (⟨0, by omega⟩ : Fin (u + v)) ∈ s₁
  · have h02 : (⟨0, by omega⟩ : Fin (u + v)) ∈ s₂ := h0.mp h01
    have hsh : shift u v s₁ = shift u v s₂ := by
      simpa [stepS, h01, h02] using heq
    exact shift_eq_imp_eq hu huv h0 hsh
  · have h02 : (⟨0, by omega⟩ : Fin (u + v)) ∉ s₂ := h0not.mp h01
    have hv1' : (⟨v - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s₁ := by
      rw [mem_shift_sub_one (by omega) (by omega)]
      exact hv₁ h01
    have hv2' : (⟨v - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s₂ := by
      rw [mem_shift_sub_one (by omega) (by omega)]
      exact hv₂ h02
    have hvm1 : ∀ s, (⟨0, by omega⟩ : Fin (u + v)) ∉ s →
        (⟨v - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s →
        ((⟨v - 1, by omega⟩ : Fin (u + v)) ∈ stepS hu huv s ↔
          (⟨u, by omega⟩ : Fin (u + v)) ∈ s) := by
      intro s hs0 hsv
      unfold stepS
      rw [if_neg hs0]
      split_ifs with hsu
      · simp [hsu]
      · simp only [Finset.mem_insert, hsu, iff_false, not_or]
        refine ⟨?_, ?_, hsv⟩
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hu_iff : ((⟨u, by omega⟩ : Fin (u + v)) ∈ s₁) ↔ ((⟨u, by omega⟩ : Fin (u + v)) ∈ s₂) := by
      rw [← hvm1 s₁ h01 hv1', ← hvm1 s₂ h02 hv2', heq]
    have hw1 : (⟨u + v - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s₁ := wm1_not_mem_shift hu s₁
    have hw2 : (⟨u + v - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s₂ := wm1_not_mem_shift hu s₂
    by_cases hu1 : (⟨u, by omega⟩ : Fin (u + v)) ∈ s₁
    · have hu2 : (⟨u, by omega⟩ : Fin (u + v)) ∈ s₂ := hu_iff.mp hu1
      have hins :
          insert (⟨v - 1, by omega⟩ : Fin (u + v))
            (insert ⟨u + v - 1, by omega⟩ (shift u v s₁)) =
          insert (⟨v - 1, by omega⟩ : Fin (u + v))
            (insert ⟨u + v - 1, by omega⟩ (shift u v s₂)) := by
        simpa [stepS, h01, h02, hu1, hu2] using heq
      have hsh : shift u v s₁ = shift u v s₂ := by
        ext k
        by_cases hkv : k = ⟨v - 1, by omega⟩
        · subst hkv; simp [hv1', hv2']
        · by_cases hkw : k = ⟨u + v - 1, by omega⟩
          · subst hkw; simp [hw1, hw2]
          · have hmem := Finset.ext_iff.mp hins k
            simpa [hkv, hkw] using hmem
      exact shift_eq_imp_eq hu huv h0 hsh
    · have hu2 : (⟨u, by omega⟩ : Fin (u + v)) ∉ s₂ := fun h => hu1 (hu_iff.mpr h)
      have hu1' : (⟨u - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s₁ := by
        rw [mem_shift_sub_one (by omega) (by omega)]
        exact hu1
      have hu2' : (⟨u - 1, by omega⟩ : Fin (u + v)) ∉ shift u v s₂ := by
        rw [mem_shift_sub_one (by omega) (by omega)]
        exact hu2
      have hins :
          insert (⟨u - 1, by omega⟩ : Fin (u + v))
            (insert ⟨u + v - 1, by omega⟩ (shift u v s₁)) =
          insert (⟨u - 1, by omega⟩ : Fin (u + v))
            (insert ⟨u + v - 1, by omega⟩ (shift u v s₂)) := by
        simpa [stepS, h01, h02, hu1, hu2] using heq
      have hsh : shift u v s₁ = shift u v s₂ := by
        ext k
        by_cases hku : k = ⟨u - 1, by omega⟩
        · subst hku; simp [hu1', hu2']
        · by_cases hkw : k = ⟨u + v - 1, by omega⟩
          · subst hkw; simp [hw1, hw2]
          · have hmem := Finset.ext_iff.mp hins k
            simpa [hku, hkw] using hmem
      exact shift_eq_imp_eq hu huv h0 hsh

private lemma S_sub_eq_empty (hu : 0 < u) (huv : u < v) :
    ∀ i d : ℕ, S hu huv (i + d) = S hu huv i → S hu huv d = ∅ := by
  intro i d
  induction i with
  | zero =>
    intro h
    simpa [S] using h
  | succ i ih =>
    intro h
    apply ih
    have h' : stepS hu huv (S hu huv (i + d)) = stepS hu huv (S hu huv i) := by
      simpa [Nat.succ_add, S] using h
    exact stepS_inj hu huv (S_valid hu huv (i + d)) (S_valid hu huv i) h'

private lemma disjoint_tripleAt_of_lt (hu : 0 < u) (huv : u < v) {a b : ℕ}
    (hab : a < b) (hb0 : (⟨0, by omega⟩ : Fin (u + v)) ∉ S hu huv b) :
    Disjoint (tripleAt hu huv a) (tripleAt hu huv b) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  have hle : z ≤ a + (u + v) := le_of_mem_tripleAt hu huv hza
  unfold tripleAt at hzb
  rw [if_neg hb0] at hzb
  split_ifs at hzb with hbu
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hzb
    rcases hzb with rfl | rfl | rfl
    · exact hb0 ((mem_S_iff hu huv z ⟨0, by omega⟩).mpr ⟨a, hab, by simpa using hza⟩)
    · exact S_valid hu huv b hb0 ((mem_S_iff hu huv b ⟨v, by omega⟩).mpr ⟨a, hab, hza⟩)
    · omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hzb
    rcases hzb with rfl | rfl | rfl
    · exact hb0 ((mem_S_iff hu huv z ⟨0, by omega⟩).mpr ⟨a, hab, by simpa using hza⟩)
    · exact hbu ((mem_S_iff hu huv b ⟨u, by omega⟩).mpr ⟨a, hab, hza⟩)
    · omega

private lemma case_lt {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (Finset ℕ),
      (∀ T ∈ P, IsHistoric u v T) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      P.biUnion id = Finset.range (n + 1) := by
  obtain ⟨i, j, hij, hSij⟩ := Finite.exists_ne_map_eq_of_infinite (S hu huv)
  have hN : ∃ N : ℕ, 0 < N ∧ S hu huv N = ∅ := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, S_sub_eq_empty hu huv i (j - i) ?_⟩
      rwa [show i + (j - i) = j by omega, eq_comm]
    · refine ⟨i - j, by omega, S_sub_eq_empty hu huv j (i - j) ?_⟩
      rwa [show j + (i - j) = i by omega]
  rcases hN with ⟨N, hNpos, hSN⟩
  have hWN : u + v < N := by
    by_contra hle
    have hmem : (⟨u + v - N, by omega⟩ : Fin (u + v)) ∈ S hu huv N := by
      refine (mem_S_iff hu huv N ⟨u + v - N, by omega⟩).mpr ⟨0, hNpos, ?_⟩
      have h0 : tripleAt hu huv 0 = {0, u, u + v} := by
        simp [tripleAt, S]
      rw [h0]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hSN] at hmem
    exact Finset.notMem_empty _ hmem
  let active : Finset ℕ :=
    (Finset.range N).filter (fun x => (⟨0, by omega⟩ : Fin (u + v)) ∉ S hu huv x)
  let P : Finset (Finset ℕ) := active.image (tripleAt hu huv)
  refine ⟨N - 1, by omega, P, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, hx, rfl⟩
    have hx0 : (⟨0, by omega⟩ : Fin (u + v)) ∉ S hu huv x := (Finset.mem_filter.mp hx).2
    unfold tripleAt
    rw [if_neg hx0]
    split_ifs
    · refine ⟨x, x + v, x + (u + v), by omega, by omega, rfl, ?_⟩
      have h1 : x + (u + v) - (x + v) = u := by omega
      have h2 : x + v - x = v := by omega
      rw [h1, h2]
    · refine ⟨x, x + u, x + (u + v), by omega, by omega, rfl, ?_⟩
      have h1 : x + (u + v) - (x + u) = v := by omega
      have h2 : x + u - x = u := by omega
      rw [h1, h2, Finset.pair_comm]
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp hT₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨b, hb, rfl⟩
    have ha0 : (⟨0, by omega⟩ : Fin (u + v)) ∉ S hu huv a := (Finset.mem_filter.mp ha).2
    have hb0 : (⟨0, by omega⟩ : Fin (u + v)) ∉ S hu huv b := (Finset.mem_filter.mp hb).2
    have hab : a ≠ b := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hab with h | h
    · exact disjoint_tripleAt_of_lt hu huv h hb0
    · exact (disjoint_tripleAt_of_lt hu huv h ha0).symm
  · have hN1 : N - 1 + 1 = N := by omega
    rw [hN1]
    ext y
    simp only [P, active, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, id_eq]
    constructor
    · rintro ⟨_, ⟨x, ⟨hxN, _⟩, rfl⟩, hyx⟩
      by_contra hge
      have hle := le_of_mem_tripleAt hu huv hyx
      have hmem : (⟨y - N, by omega⟩ : Fin (u + v)) ∈ S hu huv N := by
        refine (mem_S_iff hu huv N ⟨y - N, by omega⟩).mpr ⟨x, hxN, ?_⟩
        dsimp only
        rwa [show N + (y - N) = y by omega]
      rw [hSN] at hmem
      exact Finset.notMem_empty _ hmem
    · intro hyN
      by_cases hy0 : (⟨0, by omega⟩ : Fin (u + v)) ∈ S hu huv y
      · rcases (mem_S_iff hu huv y ⟨0, by omega⟩).mp hy0 with ⟨a, hay, haya⟩
        have ha0 : (⟨0, by omega⟩ : Fin (u + v)) ∉ S hu huv a := by
          intro h
          unfold tripleAt at haya
          rw [if_pos h] at haya
          exact Finset.notMem_empty _ haya
        refine ⟨tripleAt hu huv a, ⟨a, ⟨by omega, ha0⟩, rfl⟩, ?_⟩
        simpa using haya
      · refine ⟨tripleAt hu huv y, ⟨y, ⟨hyN, hy0⟩, rfl⟩, ?_⟩
        unfold tripleAt
        rw [if_neg hy0]
        split_ifs <;> simp

end MainCase

end OMA.Mo70501

theorem OMA.solution : type_of% @OMA.S_mo_70501.main := by
  intro u v hu hv
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact OMA.Mo70501.case_lt hu huv
  · exact OMA.Mo70501.case_eq hu
  · obtain ⟨n, hn, P, hhist, hdisj, hunion⟩ := OMA.Mo70501.case_lt hv hvu
    exact ⟨n, hn, P, fun T hT => OMA.Mo70501.isHistoric_symm (hhist T hT), hdisj, hunion⟩
