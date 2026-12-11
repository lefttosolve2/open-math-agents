import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1
import Mathlib

/-!
Step `Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R1.H1`: the apex inequality.
For `M = 2 * n - 1` labels with `(NZ)+(WA)` (no `(TB)` needed) and every class `c < M`:
`N <= 2 ^ (n - 1) + #(apexes of class c)`.

Proof. Call a point `Up` if it has a ray in direction `c - 1`, `c` or `c + 1`, and `Down` if it has
one in direction `c - 1 + M`, `c + M` or `c + 1 + M` (mod `2M`).
* Two rays of one point never differ by `M - 1`, `M` or `M + 1` (`angle`; this is `(NZ)+(WA)`).
  So a point that is both `Up` and `Down` is an apex (`apex_of_up_down`).
* Two points that are both not `Down` (or both not `Up`) cannot be joined by a label in class
  `c - 1`, `c` or `c + 1`. Hence their label `d` is caught by one of the `n - 2` samples
  `s = c + 3, c + 5, .., c + M - 2`: `s` is `d` or `d + 1` mod `M` (`sample_exists`). The bit
  "has a ray in direction `s - 1` or `s`" then separates the two points, again by `angle`
  (`near_sep`). So each of the two sets injects into `Fin (n - 2) -> Bool` and has at most
  `2 ^ (n - 2)` points (`card_le_two_pow_of_near`).
* Every point is not `Down`, or not `Up`, or an apex: `N <= 2 * 2 ^ (n - 2) + #apexes`.

-- Credit: @Ezio99
-/

namespace OMA.SendovApex

/-- Direction of the ray from `p` to `q`, in `[0, 2M)`: the label for `p < q`, the label plus `M`
otherwise. -/
def dir {M N : ℕ} (a : Fin N → Fin N → Fin M) (p q : Fin N) : ℕ :=
  if p < q then (a p q : ℕ) else (a q p : ℕ) + M

/-- `p` is the apex of a maximal angle around class `c`: it has rays in directions `c - 1` and
`c + 1 + M`, or in directions `c - 1 + M` and `c + 1` (all mod `2M`). -/
def IsApex {M N : ℕ} (a : Fin N → Fin N → Fin M) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q r : Fin N, q ≠ p ∧ r ≠ p ∧
    ((dir a p q + 1 ≡ c [MOD 2 * M] ∧ dir a p r ≡ c + 1 + M [MOD 2 * M]) ∨
     (dir a p q + 1 ≡ c + M [MOD 2 * M] ∧ dir a p r ≡ c + 1 [MOD 2 * M]))

section Apex

lemma dir_lt {M N : ℕ} (a : Fin N → Fin N → Fin M) (p q : Fin N) : dir a p q < 2 * M := by
  unfold dir
  split_ifs
  · have := (a p q).isLt; omega
  · have := (a q p).isLt; omega

lemma dir_of_lt {M N : ℕ} (a : Fin N → Fin N → Fin M) {p q : Fin N} (h : p < q) :
    dir a p q = (a p q : ℕ) := by
  simp [dir, h]

lemma dir_of_gt {M N : ℕ} (a : Fin N → Fin N → Fin M) {p q : Fin N} (h : q < p) :
    dir a p q = (a q p : ℕ) + M := by
  simp [dir, not_lt.mpr h.le]

/-- Two rays of one point never differ by `M - 1`, `M` or `M + 1` (mod `2M`). -/
lemma angle {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {p q r : Fin N} (hq : q ≠ p) (hr : r ≠ p) :
    dir a p r + 1 ≠ dir a p q + M ∧ dir a p r ≠ dir a p q + M ∧ dir a p r ≠ dir a p q + M + 1 ∧
    dir a p r + M + 1 ≠ dir a p q ∧ dir a p r + M ≠ dir a p q ∧ dir a p r + M ≠ dir a p q + 1 := by
  rcases lt_or_gt_of_ne hq with hq' | hq' <;> rcases lt_or_gt_of_ne hr with hr' | hr'
  · rw [dir_of_gt a hq', dir_of_gt a hr']
    have h1 := hWAL q r p hq' hr'
    have h2 := hWAL r q p hr' hq'
    have := (a q p).isLt
    have := (a r p).isLt
    omega
  · rw [dir_of_gt a hq', dir_of_lt a hr']
    have h1 := hNZ q p r hq' hr'
    have := (a q p).isLt
    have := (a p r).isLt
    omega
  · rw [dir_of_lt a hq', dir_of_gt a hr']
    have h1 := hNZ r p q hr' hq'
    have := (a r p).isLt
    have := (a p q).isLt
    omega
  · rw [dir_of_lt a hq', dir_of_lt a hr']
    have h1 := hWAR p q r hq' hr'
    have h2 := hWAR p r q hr' hq'
    have := (a p q).isLt
    have := (a p r).isLt
    omega

/-- `p` has a ray in direction `s - 1` or `s`. -/
def near {M N : ℕ} (a : Fin N → Fin N → Fin M) (p : Fin N) (s : ℕ) : Prop :=
  ∃ q : Fin N, q ≠ p ∧ (dir a p q = s ∨ dir a p q + 1 = s)

lemma near_sep {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {i j : Fin N} (hij : i < j) {s : ℕ}
    (hs : s = (a i j : ℕ) ∨ s = (a i j : ℕ) + 1 ∨ s = (a i j : ℕ) + M ∨ s = (a i j : ℕ) + 1 + M) :
    ¬(near a i s ↔ near a j s) := by
  have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
  have hdj : dir a j i = (a i j : ℕ) + M := dir_of_gt a hij
  have hji : j ≠ i := hij.ne'
  have hij' : i ≠ j := hij.ne
  intro hiff
  rcases hs with hs | hs | hs | hs
  · have hi : near a i s := ⟨j, hji, Or.inl (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mp hi
    have := angle a hNZ hWAR hWAL hq hij'
    omega
  · have hi : near a i s := ⟨j, hji, Or.inr (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mp hi
    have := angle a hNZ hWAR hWAL hq hij'
    omega
  · have hj : near a j s := ⟨i, hij', Or.inl (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mpr hj
    have := angle a hNZ hWAR hWAL hq hji
    omega
  · have hj : near a j s := ⟨i, hij', Or.inr (by omega)⟩
    obtain ⟨q, hq, hqs⟩ := hiff.mpr hj
    have := angle a hNZ hWAR hWAL hq hji
    omega

lemma card_le_two_pow_of_near {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (d : ℕ) (pos : Fin d → ℕ) (T : Finset (Fin N))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i < j → ∃ k : Fin d,
      pos k = (a i j : ℕ) ∨ pos k = (a i j : ℕ) + 1 ∨ pos k = (a i j : ℕ) + M ∨
        pos k = (a i j : ℕ) + 1 + M) :
    T.card ≤ 2 ^ d := by
  classical
  let f : Fin N → (Fin d → Bool) := fun p k => decide (near a p (pos k))
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := hsep x hx y hy hlt
      have hk' := congr_fun hxy k
      simp only [f, decide_eq_decide] at hk'
      exact near_sep a hNZ hWAR hWAL hlt hk hk'
    · obtain ⟨k, hk⟩ := hsep y hy x hx hgt
      have hk' := congr_fun hxy k
      simp only [f, decide_eq_decide] at hk'
      exact near_sep a hNZ hWAR hWAL hgt hk hk'.symm
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- `p` has a ray in direction `c - 1`, `c` or `c + 1` (mod `2M`, for `c < M`). -/
def Up {M N : ℕ} (a : Fin N → Fin N → Fin M) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q : Fin N, q ≠ p ∧
    (dir a p q + 1 = c ∨ dir a p q = c ∨ dir a p q = c + 1 ∨ dir a p q + 1 = c + 2 * M)

/-- `p` has a ray in direction `c - 1 + M`, `c + M` or `c + 1 + M` (mod `2M`, for `c < M`). -/
def Down {M N : ℕ} (a : Fin N → Fin N → Fin M) (c : ℕ) (p : Fin N) : Prop :=
  ∃ q : Fin N, q ≠ p ∧
    (dir a p q + 1 = c + M ∨ dir a p q = c + M ∨ dir a p q = c + 1 + M ∨
      dir a p q + 2 * M = c + 1 + M)

lemma modEq_of_eq_add {L x y : ℕ} (h : x = y + L) : x ≡ y [MOD L] := by
  subst h; exact Nat.add_mod_right y L

lemma modEq_of_add_eq {L x y : ℕ} (h : x + L = y) : x ≡ y [MOD L] := by
  subst h; exact (Nat.add_mod_right x L).symm

lemma apex_of_up_down {M N : ℕ} (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {c : ℕ} (hc : c < M) {p : Fin N} (hu : Up a c p) (hd : Down a c p) : IsApex a c p := by
  obtain ⟨q, hq, hx⟩ := hu
  obtain ⟨r, hr, hy⟩ := hd
  have hang := angle a hNZ hWAR hWAL hq hr
  have hxl := dir_lt a p q
  have hyl := dir_lt a p r
  have key : ((dir a p q + 1 = c ∨ dir a p q + 1 = c + 2 * M) ∧
        (dir a p r = c + 1 + M ∨ dir a p r + 2 * M = c + 1 + M)) ∨
      (dir a p r + 1 = c + M ∧ dir a p q = c + 1) := by omega
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨q, r, hq, hr, Or.inl ⟨?_, ?_⟩⟩
    · rcases h1 with h | h
      · rw [h]
      · exact modEq_of_eq_add h
    · rcases h2 with h | h
      · rw [h]
      · exact modEq_of_add_eq h
  · refine ⟨r, q, hr, hq, Or.inr ⟨?_, ?_⟩⟩
    · rw [h1]
    · rw [h2]

lemma sample_exists {n c d0 : ℕ} (hn : 3 ≤ n) (hc : c < 2 * n - 1) (hd : d0 < 2 * n - 1)
    (h1 : d0 + 1 ≠ c) (h2 : d0 ≠ c) (h3 : d0 ≠ c + 1) (h4 : d0 + 1 ≠ c + (2 * n - 1))
    (h5 : d0 + (2 * n - 1) ≠ c + 1) :
    ∃ k : Fin (n - 2), c + 3 + 2 * (k : ℕ) = d0 ∨ c + 3 + 2 * (k : ℕ) = d0 + 1 ∨
      c + 3 + 2 * (k : ℕ) = d0 + (2 * n - 1) ∨ c + 3 + 2 * (k : ℕ) = d0 + 1 + (2 * n - 1) := by
  by_cases h : c + 2 ≤ d0
  · exact ⟨⟨(d0 - c - 2) / 2, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨(d0 + (2 * n - 1) - c - 2) / 2, by omega⟩, by dsimp only; omega⟩

/-- **Apex inequality.** For every class `c`: `N ≤ 2^(n-1) + #(apexes of maximal angles around c)`. -/
theorem card_le_add_apex {n N : ℕ} (hn : 3 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (c : ℕ) (hc : c < 2 * n - 1) :
    N ≤ 2 ^ (n - 1) + {p : Fin N | IsApex a c p}.ncard := by
  classical
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 1 - 1) := by
    intro j k₁ k₂ h1 h2
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega]
    exact hWAR j k₁ k₂ h1 h2
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 1 - 1) := by
    intro i₁ i₂ j h1 h2
    rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega]
    exact hWAL i₁ i₂ j h1 h2
  let S : Finset (Fin N) := Finset.univ.filter (fun p => IsApex a c p)
  let A : Finset (Fin N) := Finset.univ.filter (fun p => ¬ Down a c p)
  let B : Finset (Fin N) := Finset.univ.filter (fun p => ¬ Up a c p)
  have hA : A.card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_near a hNZ hWAR' hWAL' (n - 2) (fun k => c + 3 + 2 * (k : ℕ)) A
    intro i hi j hj hij
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
    have hdj : dir a j i = (a i j : ℕ) + (2 * n - 1) := dir_of_gt a hij
    have hlt := (a i j).isLt
    have h1 : ¬(dir a i j + 1 = c + (2 * n - 1) ∨ dir a i j = c + (2 * n - 1) ∨
        dir a i j = c + 1 + (2 * n - 1) ∨ dir a i j + 2 * (2 * n - 1) = c + 1 + (2 * n - 1)) :=
      fun h => hi ⟨j, hij.ne', h⟩
    have h2 : ¬(dir a j i + 1 = c + (2 * n - 1) ∨ dir a j i = c + (2 * n - 1) ∨
        dir a j i = c + 1 + (2 * n - 1) ∨ dir a j i + 2 * (2 * n - 1) = c + 1 + (2 * n - 1)) :=
      fun h => hj ⟨i, hij.ne, h⟩
    rw [hdi] at h1
    rw [hdj] at h2
    exact sample_exists hn hc hlt (by omega) (by omega) (by omega) (by omega) (by omega)
  have hB : B.card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_near a hNZ hWAR' hWAL' (n - 2) (fun k => c + 3 + 2 * (k : ℕ)) B
    intro i hi j hj hij
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hdi : dir a i j = (a i j : ℕ) := dir_of_lt a hij
    have hdj : dir a j i = (a i j : ℕ) + (2 * n - 1) := dir_of_gt a hij
    have hlt := (a i j).isLt
    have h1 : ¬(dir a i j + 1 = c ∨ dir a i j = c ∨ dir a i j = c + 1 ∨
        dir a i j + 1 = c + 2 * (2 * n - 1)) :=
      fun h => hi ⟨j, hij.ne', h⟩
    have h2 : ¬(dir a j i + 1 = c ∨ dir a j i = c ∨ dir a j i = c + 1 ∨
        dir a j i + 1 = c + 2 * (2 * n - 1)) :=
      fun h => hj ⟨i, hij.ne, h⟩
    rw [hdi] at h1
    rw [hdj] at h2
    exact sample_exists hn hc hlt (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ A ∪ B ∪ S := by
    intro p _
    simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hd : Down a c p
    · by_cases hu : Up a c p
      · exact Or.inr (apex_of_up_down a hNZ hWAR' hWAL' hc hu hd)
      · exact Or.inl (Or.inr hu)
    · exact Or.inl (Or.inl hd)
  have hcard : N ≤ A.card + B.card + S.card := by
    have h0 : (Finset.univ : Finset (Fin N)).card = N := by simp
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (A ∪ B) S
    have h3 := Finset.card_union_le A B
    omega
  have hSn : {p : Fin N | IsApex a c p}.ncard = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext p
    simp [S]
  have hpow : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    ring
  rw [hSn]
  omega

end Apex

end OMA.SendovApex

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1.H1 := by
  intro n N hn a hNZ hWAR hWAL dir c hc
  exact OMA.SendovApex.card_le_add_apex (by omega) a hNZ hWAR hWAL c hc
