import OMAStatements.S_mo_285791
import Mathlib

namespace OMA.S_mo_285791
open scoped BigOperators

private lemma telescope_sum_le (u v : ℕ → ℝ) (h : ∀ j, u (j + 1) ≤ v j)
    (hv : ∀ j, 0 ≤ v j) (k : ℕ) (hk : 0 < k) :
    ∑ j ∈ Finset.range k, (u j - v j) ≤ u 0 := by
  have haux : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (u j - v j) ≤ u 0 - v m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [h m]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  linarith [haux m, hv m]

private lemma strictMono_eq_of_image_eq {k m : ℕ} {f g : Fin k → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  by_contra hne
  have hex : ∃ n : ℕ, ∃ hn : n < k, f ⟨n, hn⟩ ≠ g ⟨n, hn⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact congrArg Fin.val (hall i.val i.isLt)
  let n := Nat.find hex
  obtain ⟨hn, hdiff⟩ := Nat.find_spec hex
  have hlt : ∀ j : Fin k, j.val < n → f j = g j := by
    intro j hj
    by_contra hjne
    exact Nat.find_min hex hj ⟨j.isLt, hjne⟩
  have wlog_lt : ∀ (f' g' : Fin k → Fin m), StrictMono f' → StrictMono g' →
      Finset.univ.image f' = Finset.univ.image g' →
      (∀ j : Fin k, j.val < n → f' j = g' j) →
      f' ⟨n, hn⟩ < g' ⟨n, hn⟩ → False := by
    intro f' g' hf' hg' himg' hlt' hlt_n
    have hmem : f' ⟨n, hn⟩ ∈ Finset.univ.image g' := by
      rw [← himg']
      exact Finset.mem_image_of_mem f' (Finset.mem_univ _)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    by_cases hjn : j.val < n
    · have h1 : f' j = g' j := hlt' j hjn
      have h2 : f' j < f' ⟨n, hn⟩ := hf' (Fin.mk_lt_mk.mpr hjn)
      rw [h1, hj] at h2
      exact lt_irrefl _ h2
    · have hle : (⟨n, hn⟩ : Fin k) ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hjn)
      have h2 : g' ⟨n, hn⟩ ≤ g' j := hg'.monotone hle
      rw [hj] at h2
      exact not_lt_of_ge h2 hlt_n
  rcases lt_or_gt_of_ne hdiff with h1 | h2
  · exact wlog_lt f g hf hg himg hlt h1
  · exact wlog_lt g f hg hf himg.symm (fun j hj => (hlt j hj).symm) h2

private lemma prefix_sum_inj {k S : ℕ} (q1 q2 : Fin k → ℕ)
    (hq1 : ∑ j : Fin k, q1 j ≤ S) (hq2 : ∑ j : Fin k, q2 j ≤ S)
    (heq : Finset.univ.image (fun j : Fin k =>
        (⟨(∑ l ∈ Finset.univ.filter (· ≤ j), q1 l) + j.val, by
          have h1 : ∑ l ∈ Finset.univ.filter (· ≤ j), q1 l ≤ ∑ l : Fin k, q1 l :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega⟩ : Fin (S + k))) =
      Finset.univ.image (fun j : Fin k =>
        (⟨(∑ l ∈ Finset.univ.filter (· ≤ j), q2 l) + j.val, by
          have h2 : ∑ l ∈ Finset.univ.filter (· ≤ j), q2 l ≤ ∑ l : Fin k, q2 l :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega⟩ : Fin (S + k)))) : q1 = q2 := by
  let f1 : Fin k → Fin (S + k) := fun j =>
    ⟨(∑ l ∈ Finset.univ.filter (· ≤ j), q1 l) + j.val, by
      have h1 : ∑ l ∈ Finset.univ.filter (· ≤ j), q1 l ≤ ∑ l : Fin k, q1 l :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega⟩
  let f2 : Fin k → Fin (S + k) := fun j =>
    ⟨(∑ l ∈ Finset.univ.filter (· ≤ j), q2 l) + j.val, by
      have h2 : ∑ l ∈ Finset.univ.filter (· ≤ j), q2 l ≤ ∑ l : Fin k, q2 l :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega⟩
  have hsm : ∀ (q : Fin k → ℕ) (hq : ∑ j : Fin k, q j ≤ S),
      StrictMono (fun j : Fin k =>
        (⟨(∑ l ∈ Finset.univ.filter (· ≤ j), q l) + j.val, by
          have h1 : ∑ l ∈ Finset.univ.filter (· ≤ j), q l ≤ ∑ l : Fin k, q l :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega⟩ : Fin (S + k))) := by
    intro q _ a b hab
    change (∑ l ∈ Finset.univ.filter (· ≤ a), q l) + a.val <
           (∑ l ∈ Finset.univ.filter (· ≤ b), q l) + b.val
    have hsub : Finset.univ.filter (· ≤ a) ⊆ Finset.univ.filter (· ≤ b) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact le_trans hx (le_of_lt hab)
    have hsum : ∑ l ∈ Finset.univ.filter (· ≤ a), q l ≤
                ∑ l ∈ Finset.univ.filter (· ≤ b), q l :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hval : a.val < b.val := hab
    omega
  have hfeq : f1 = f2 := strictMono_eq_of_image_eq (hsm q1 hq1) (hsm q2 hq2) heq
  have hps : ∀ j : Fin k, ∑ l ∈ Finset.univ.filter (· ≤ j), q1 l =
                          ∑ l ∈ Finset.univ.filter (· ≤ j), q2 l := by
    intro j
    have h := congrArg Fin.val (congrFun hfeq j)
    dsimp [f1, f2] at h
    omega
  funext j
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hfilt : Finset.univ.filter (· ≤ j) = {j} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx; ext; omega
      · intro hx; rw [hx]
    have h := hps j
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h
  · let j' : Fin k := ⟨j.val - 1, by omega⟩
    have hsplit : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· ≤ j')) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxj : x = j
        · left; exact hxj
        · right
          have : x.val ≠ j.val := fun h => hxj (Fin.ext h)
          have : x.val ≤ j.val := hx
          change x.val ≤ j.val - 1
          omega
      · rintro (rfl | hx)
        · exact le_rfl
        · change x.val ≤ j.val - 1 at hx
          change x.val ≤ j.val
          omega
    have hnotmem : j ∉ Finset.univ.filter (· ≤ j') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ¬ (j.val ≤ j.val - 1)
      omega
    have h1 := hps j
    have h2 := hps j'
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, h2] at h1
    omega

private lemma antitone_point_le {d : ℕ} {q : Fin d → ℝ}
    (hant : Antitone q) (hnn : ∀ i, 0 ≤ q i) (hsum : ∑ i : Fin d, q i = 1)
    {r : ℕ} (hr : r < d) :
    q ⟨r, hr⟩ ≤ 1 / ((r : ℝ) + 1) := by
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val ≤ r)
  have hcard : S.card = r + 1 := by
    have heq : S = (Finset.range (r + 1)).attach.image
        (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin d)) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hi
        exact ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hle1 : (S.card : ℝ) * q ⟨r, hr⟩ ≤ ∑ i ∈ S, q i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun i hi => hant (Finset.mem_filter.mp hi).2)
  have hle2 : ∑ i ∈ S, q i ≤ ∑ i : Fin d, q i :=
    Finset.sum_le_univ_sum_of_nonneg hnn
  rw [hcard] at hle1
  rw [hsum] at hle2
  have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  push_cast at hle1
  linarith

private lemma floor_abs_sub_lt {x y s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (heq : ⌊s * x⌋₊ = ⌊s * y⌋₊) : |x - y| < 1 / s := by
  have hx1 : (⌊s * x⌋₊ : ℝ) ≤ s * x := Nat.floor_le (mul_nonneg hs.le hx)
  have hx2 : s * x < (⌊s * x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s * x)
  have hy1 : (⌊s * y⌋₊ : ℝ) ≤ s * y := Nat.floor_le (mul_nonneg hs.le hy)
  have hy2 : s * y < (⌊s * y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (s * y)
  rw [heq] at hx1 hx2
  have h1 : |s * x - s * y| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos hs] at h1
  rw [lt_div_iff₀ hs]
  linarith

theorem w_main : ∀ (ε : ℝ), 0 < ε →
    ¬ ∃ t : ℝ, 0 < t ∧ ∀ D : ℕ,
      ∃ (d N : ℕ) (p : Fin N → Fin d → ℝ),
        D ≤ d ∧ Real.exp (t * (d : ℝ)) ≤ (N : ℝ) ∧
        (∀ a : Fin N, Antitone (p a) ∧ (∀ i, 0 ≤ p a i) ∧
          (∑ i : Fin d, p a i) = 1) ∧
        ∀ a b : Fin N, a ≠ b → ε < ∑ i : Fin d, |p a i - p b i| := by
  intro ε hε ⟨t, ht, hD⟩
  let M : ℕ := ⌈4 / ε⌉₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_gt : 4 / ε < (M : ℝ) := by
    have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((M : ℕ) : ℝ) = (⌈4 / ε⌉₊ : ℝ) + 1 := by simp [M]
    linarith
  have hM_inv : 1 / (M : ℝ) < ε / 4 := by
    have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    rw [div_lt_div_iff₀ hMr (by norm_num : (0 : ℝ) < 4)]
    have := (div_lt_iff₀ hε).mp hM_gt
    linarith
  let B : ℕ := ⌈2 * ((M : ℝ) + 1) * Real.log 2 / t⌉₊ + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_gt : 2 * ((M : ℝ) + 1) * Real.log 2 / t < (B : ℝ) := by
    have h1 := Nat.le_ceil (2 * ((M : ℝ) + 1) * Real.log 2 / t)
    have h2 : ((B : ℕ) : ℝ) = (⌈2 * ((M : ℝ) + 1) * Real.log 2 / t⌉₊ : ℝ) + 1 := by simp [B]
    linarith
  have hB_rate : ((M : ℝ) + 1) * Real.log 2 / (B : ℝ) < t / 2 := by
    have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
    rw [div_lt_div_iff₀ hBr (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ ht).mp hB_gt
    linarith
  let r : ℕ := M * B
  have hr_pos : 0 < r := Nat.mul_pos hM_pos hB_pos
  have hBr_bound : (B : ℝ) / ((r : ℝ) + 1) < ε / 4 := by
    have hrr : (r : ℝ) = (M : ℝ) * (B : ℝ) := by simp [r]
    have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
    have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have h1 : (B : ℝ) / ((r : ℝ) + 1) < (B : ℝ) / (r : ℝ) := by
      apply div_lt_div_of_pos_left hBr (by positivity) (by linarith)
    have h2 : (B : ℝ) / (r : ℝ) = 1 / (M : ℝ) := by
      rw [hrr]; field_simp
    linarith
  let C0 : ℝ := (r : ℝ) * Real.log ((M * r + 1 : ℕ) : ℝ) + ((M : ℝ) + 1) * Real.log 2
  let D : ℕ := max (r + 1) (⌈2 * C0 / t⌉₊ + 1)
  obtain ⟨d, N, p, hdD, hNexp, hp, hsep⟩ := hD D
  have hrd : r < d := by
    have : r + 1 ≤ D := le_max_left _ _
    omega
  have hd_pos : 0 < d := by omega
  have hd_big : C0 < (t / 2) * (d : ℝ) := by
    have h1 : ⌈2 * C0 / t⌉₊ + 1 ≤ D := le_max_right _ _
    have h2 : (⌈2 * C0 / t⌉₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast le_trans h1 hdD
    have h3 : 2 * C0 / t ≤ (⌈2 * C0 / t⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : 2 * C0 / t < (d : ℝ) := by linarith
    have h5 := (div_lt_iff₀ ht).mp h4
    linarith
  let k : ℕ := (d - r) / B + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  let blk : Fin k → Finset (Fin d) := fun j =>
    Finset.univ.filter (fun i : Fin d => r ≤ i.val ∧ (i.val - r) / B = j.val)
  let idxLo : Fin k → Fin d := fun j => ⟨min (r + j.val * B) (d - 1), by omega⟩
  let idxHi : Fin k → Fin d := fun j => ⟨min (r + (j.val + 1) * B - 1) (d - 1), by omega⟩
  let c : (Fin d → ℝ) → Fin k → ℝ := fun q j => q (idxHi j)
  let s : (Fin d → ℝ) → Fin k → ℝ := fun q j => ((blk j).card : ℝ) * c q j
  have hblk_card : ∀ j : Fin k, (blk j).card ≤ B := by
    intro j
    let f : Fin d → ℕ := fun i => i.val - (r + j.val * B)
    have hsub : (blk j).image f ⊆ Finset.range B := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      have hdiv := Nat.div_add_mod (i.val - r) B
      have hmod := Nat.mod_lt (i.val - r) hB_pos
      have h1 : B * j.val + (i.val - r) % B = i.val - r := by rw [← hi.2]; exact hdiv
      have h2 : j.val * B = B * j.val := Nat.mul_comm _ _
      dsimp [f]
      omega
    have hinj : Set.InjOn f (blk j : Set (Fin d)) := by
      intro i1 hi1 i2 hi2 hfeq
      simp only [Finset.mem_coe, blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      have h1 : r + j.val * B ≤ i1.val := by
        have := Nat.div_mul_le_self (i1.val - r) B
        rw [hi1.2] at this
        omega
      have h2 : r + j.val * B ≤ i2.val := by
        have := Nat.div_mul_le_self (i2.val - r) B
        rw [hi2.2] at this
        omega
      dsimp [f] at hfeq
      ext
      omega
    calc (blk j).card = ((blk j).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range B).card := Finset.card_le_card hsub
      _ = B := Finset.card_range B
  have hblk_disj : Pairwise (fun j1 j2 : Fin k => Disjoint (blk j1) (blk j2)) := by
    intro j1 j2 hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hne (Fin.ext (hi1.2.symm.trans hi2.2))
  have hblk_union : Finset.univ.biUnion blk = Finset.univ.filter (fun i : Fin d => r ≤ i.val) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_filter]
    constructor
    · rintro ⟨j, hi, -⟩; exact hi
    · intro hi
      have hjlt : (i.val - r) / B < k := by
        have hle : i.val - r ≤ d - r := by omega
        have hdiv : (i.val - r) / B ≤ (d - r) / B := Nat.div_le_div_right hle
        omega
      exact ⟨⟨(i.val - r) / B, hjlt⟩, hi, rfl⟩
  have hidx_bounds : ∀ j : Fin k, ∀ i ∈ blk j, idxLo j ≤ i ∧ i ≤ idxHi j := by
    intro j i hi
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hdiv := Nat.div_add_mod (i.val - r) B
    have hmod := Nat.mod_lt (i.val - r) hB_pos
    have h1 : B * j.val + (i.val - r) % B = i.val - r := by rw [← hi.2]; exact hdiv
    have h2 : j.val * B = B * j.val := Nat.mul_comm _ _
    have h3 : (j.val + 1) * B = j.val * B + B := Nat.succ_mul _ _
    constructor
    · change min (r + j.val * B) (d - 1) ≤ i.val
      omega
    · change i.val ≤ min (r + (j.val + 1) * B - 1) (d - 1)
      omega
  have htail_approx : ∀ a : Fin N,
      ∑ j : Fin k, ∑ i ∈ blk j, |p a i - c (p a) j| < ε / 4 := by
    intro a
    obtain ⟨hant, hnn, hsum⟩ := hp a
    have hstep1 : ∀ j : Fin k,
        ∑ i ∈ blk j, |p a i - c (p a) j| ≤ (B : ℝ) * (p a (idxLo j) - c (p a) j) := by
      intro j
      have hterm : ∀ i ∈ blk j, |p a i - c (p a) j| ≤ p a (idxLo j) - c (p a) j := by
        intro i hi
        obtain ⟨hlo, hhi⟩ := hidx_bounds j i hi
        have h1 : c (p a) j ≤ p a i := hant hhi
        have h2 : p a i ≤ p a (idxLo j) := hant hlo
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      have hnonneg : 0 ≤ p a (idxLo j) - c (p a) j := by
        have hle : idxLo j ≤ idxHi j := by
          change min (r + j.val * B) (d - 1) ≤ min (r + (j.val + 1) * B - 1) (d - 1)
          have : (j.val + 1) * B = j.val * B + B := Nat.succ_mul _ _
          omega
        exact sub_nonneg.mpr (hant hle)
      calc ∑ i ∈ blk j, |p a i - c (p a) j|
          ≤ ∑ _i ∈ blk j, (p a (idxLo j) - c (p a) j) := Finset.sum_le_sum hterm
        _ = ((blk j).card : ℝ) * (p a (idxLo j) - c (p a) j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * (p a (idxLo j) - c (p a) j) := by
            gcongr
            exact_mod_cast hblk_card j
    have hstep2 : ∑ j : Fin k, (p a (idxLo j) - c (p a) j) ≤ p a ⟨r, hrd⟩ := by
      let u : ℕ → ℝ := fun j => p a ⟨min (r + j * B) (d - 1), by omega⟩
      let v : ℕ → ℝ := fun j => p a ⟨min (r + (j + 1) * B - 1) (d - 1), by omega⟩
      have htel : ∑ j ∈ Finset.range k, (u j - v j) ≤ u 0 := by
        apply telescope_sum_le u v
        · intro j
          apply hant
          change min (r + (j + 1) * B - 1) (d - 1) ≤ min (r + (j + 1) * B) (d - 1)
          omega
        · intro j; exact hnn _
        · exact hk_pos
      have heqsum : ∑ j : Fin k, (p a (idxLo j) - c (p a) j) =
          ∑ j ∈ Finset.range k, (u j - v j) :=
        Fin.sum_univ_eq_sum_range (fun j => u j - v j) k
      have hu0 : u 0 = p a ⟨r, hrd⟩ := by
        dsimp [u]
        congr 1
        ext
        simp only [zero_mul, add_zero]
        omega
      rw [heqsum, ← hu0]
      exact htel
    have hpr : p a ⟨r, hrd⟩ ≤ 1 / ((r : ℝ) + 1) := antitone_point_le hant hnn hsum hrd
    have hBr : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    calc ∑ j : Fin k, ∑ i ∈ blk j, |p a i - c (p a) j|
        ≤ ∑ j : Fin k, (B : ℝ) * (p a (idxLo j) - c (p a) j) := Finset.sum_le_sum (fun j _ => hstep1 j)
      _ = (B : ℝ) * ∑ j : Fin k, (p a (idxLo j) - c (p a) j) := (Finset.mul_sum ..).symm
      _ ≤ (B : ℝ) * p a ⟨r, hrd⟩ := mul_le_mul_of_nonneg_left hstep2 hBr
      _ ≤ (B : ℝ) * (1 / ((r : ℝ) + 1)) := mul_le_mul_of_nonneg_left hpr hBr
      _ = (B : ℝ) / ((r : ℝ) + 1) := by ring
      _ < ε / 4 := hBr_bound
  have hs_sum_le : ∀ a : Fin N, ∑ j : Fin k, s (p a) j ≤ 1 := by
    intro a
    obtain ⟨hant, hnn, hsum⟩ := hp a
    have h1 : ∀ j : Fin k, s (p a) j ≤ ∑ i ∈ blk j, p a i := by
      intro j
      dsimp [s]
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun i hi => hant (hidx_bounds j i hi).2)
    calc ∑ j : Fin k, s (p a) j
        ≤ ∑ j : Fin k, ∑ i ∈ blk j, p a i := Finset.sum_le_sum (fun j _ => h1 j)
      _ = ∑ i ∈ Finset.univ.biUnion blk, p a i := by
          rw [Finset.sum_biUnion (fun x _ y _ hxy => hblk_disj hxy)]
      _ ≤ ∑ i : Fin d, p a i := Finset.sum_le_univ_sum_of_nonneg hnn
      _ = 1 := hsum
  let qh : Fin N → Fin r → Fin (M * r + 1) := fun a i =>
    ⟨⌊((M * r : ℕ) : ℝ) * p a ⟨i.val, lt_trans i.isLt hrd⟩⌋₊, by
      obtain ⟨_, hnn, hsum⟩ := hp a
      have hle1 : p a ⟨i.val, lt_trans i.isLt hrd⟩ ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ _)
      have hle2 : ((M * r : ℕ) : ℝ) * p a ⟨i.val, lt_trans i.isLt hrd⟩ ≤ ((M * r : ℕ) : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (M * r)]
      have hfl : ⌊((M * r : ℕ) : ℝ) * p a ⟨i.val, lt_trans i.isLt hrd⟩⌋₊ ≤ M * r :=
        Nat.floor_le_of_le hle2
      omega⟩
  let qtNat : Fin N → Fin k → ℕ := fun a j =>
    ⌊((M * k : ℕ) : ℝ) * s (p a) j⌋₊
  have hqt_sum : ∀ a : Fin N, ∑ j : Fin k, qtNat a j ≤ M * k := by
    intro a
    have hle : ((∑ j : Fin k, qtNat a j : ℕ) : ℝ) ≤ ((M * k : ℕ) : ℝ) := by
      calc ((∑ j : Fin k, qtNat a j : ℕ) : ℝ)
          = ∑ j : Fin k, (qtNat a j : ℝ) := by push_cast; rfl
        _ ≤ ∑ j : Fin k, ((M * k : ℕ) : ℝ) * s (p a) j := by
            apply Finset.sum_le_sum
            intro j _
            apply Nat.floor_le
            have hnn := (hp a).2.1 (idxHi j)
            dsimp [s, c]
            positivity
        _ = ((M * k : ℕ) : ℝ) * ∑ j : Fin k, s (p a) j := (Finset.mul_sum ..).symm
        _ ≤ ((M * k : ℕ) : ℝ) * 1 := by
            gcongr
            exact hs_sum_le a
        _ = ((M * k : ℕ) : ℝ) := mul_one _
    exact_mod_cast hle
  let enc : Fin N → (Fin r → Fin (M * r + 1)) × Finset (Fin (M * k + k)) := fun a =>
    (qh a, Finset.univ.image (fun j : Fin k =>
      (⟨(∑ l ∈ Finset.univ.filter (· ≤ j), qtNat a l) + j.val, by
        have h1 : ∑ l ∈ Finset.univ.filter (· ≤ j), qtNat a l ≤ ∑ l : Fin k, qtNat a l :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have h2 := hqt_sum a
        omega⟩ : Fin (M * k + k))))
  have henc_inj : Function.Injective enc := by
    intro a b hab
    by_contra hne
    have hqh : qh a = qh b := congrArg Prod.fst hab
    have hqt_img := congrArg Prod.snd hab
    have hqt : qtNat a = qtNat b := prefix_sum_inj (qtNat a) (qtNat b) (hqt_sum a) (hqt_sum b) hqt_img
    have hhead_dist : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < r), |p a i - p b i| < ε / 4 := by
      have heq_head : Finset.univ.filter (fun i : Fin d => i.val < r) =
          Finset.univ.image (fun i : Fin r => (⟨i.val, lt_trans i.isLt hrd⟩ : Fin d)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [heq_head]
      rw [Finset.sum_image (f := fun i : Fin d => |p a i - p b i|)
        (g := fun i : Fin r => (⟨i.val, lt_trans i.isLt hrd⟩ : Fin d))
        (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      have hterm : ∀ i : Fin r,
          |p a ⟨i.val, lt_trans i.isLt hrd⟩ - p b ⟨i.val, lt_trans i.isLt hrd⟩| ≤
          1 / ((M * r : ℕ) : ℝ) := by
        intro i
        have hfl : ⌊((M * r : ℕ) : ℝ) * p a ⟨i.val, lt_trans i.isLt hrd⟩⌋₊ =
                   ⌊((M * r : ℕ) : ℝ) * p b ⟨i.val, lt_trans i.isLt hrd⟩⌋₊ :=
          congrArg Fin.val (congrFun hqh i)
        have hpos : (0 : ℝ) < ((M * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM_pos hr_pos
        exact le_of_lt (floor_abs_sub_lt hpos ((hp a).2.1 _) ((hp b).2.1 _) hfl)
      calc ∑ i : Fin r, |p a ⟨i.val, lt_trans i.isLt hrd⟩ - p b ⟨i.val, lt_trans i.isLt hrd⟩|
          ≤ ∑ _i : Fin r, (1 / ((M * r : ℕ) : ℝ)) := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (r : ℝ) * (1 / ((M * r : ℕ) : ℝ)) := by simp
        _ = 1 / (M : ℝ) := by
            have hrr : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
            have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
            push_cast
            field_simp
        _ < ε / 4 := hM_inv
    have hmid_dist : ∑ j : Fin k, ∑ i ∈ blk j, |c (p a) j - c (p b) j| < ε / 4 := by
      have hterm : ∀ j : Fin k,
          ∑ i ∈ blk j, |c (p a) j - c (p b) j| ≤ 1 / ((M * k : ℕ) : ℝ) := by
        intro j
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 : ((blk j).card : ℝ) * |c (p a) j - c (p b) j| = |s (p a) j - s (p b) j| := by
          dsimp [s]
          rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (blk j).card)]
        rw [h1]
        have hfl : ⌊((M * k : ℕ) : ℝ) * s (p a) j⌋₊ = ⌊((M * k : ℕ) : ℝ) * s (p b) j⌋₊ :=
          congrFun hqt j
        have hpos : (0 : ℝ) < ((M * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM_pos hk_pos
        have hsa : 0 ≤ s (p a) j := mul_nonneg (Nat.cast_nonneg _) ((hp a).2.1 _)
        have hsb : 0 ≤ s (p b) j := mul_nonneg (Nat.cast_nonneg _) ((hp b).2.1 _)
        exact le_of_lt (floor_abs_sub_lt hpos hsa hsb hfl)
      calc ∑ j : Fin k, ∑ i ∈ blk j, |c (p a) j - c (p b) j|
          ≤ ∑ _j : Fin k, (1 / ((M * k : ℕ) : ℝ)) := Finset.sum_le_sum (fun j _ => hterm j)
        _ = (k : ℝ) * (1 / ((M * k : ℕ) : ℝ)) := by simp
        _ = 1 / (M : ℝ) := by
            have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
            have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
            push_cast
            field_simp
        _ < ε / 4 := hM_inv
    have hsplit : ∑ i : Fin d, |p a i - p b i| =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < r), |p a i - p b i|) +
        (∑ j : Fin k, ∑ i ∈ blk j, |p a i - p b i|) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin d => i.val < r) (fun i => |p a i - p b i|)).symm
      rw [hpart]
      congr 1
      have hfilt : Finset.univ.filter (fun i : Fin d => ¬ i.val < r) =
          Finset.univ.biUnion blk := by
        rw [hblk_union]
        ext i; simp
      rw [hfilt, Finset.sum_biUnion (fun x _ y _ hxy => hblk_disj hxy)]
    have htri : ∑ j : Fin k, ∑ i ∈ blk j, |p a i - p b i| ≤
        (∑ j : Fin k, ∑ i ∈ blk j, |p a i - c (p a) j|) +
        (∑ j : Fin k, ∑ i ∈ blk j, |c (p a) j - c (p b) j|) +
        (∑ j : Fin k, ∑ i ∈ blk j, |p b i - c (p b) j|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have h1 : |p a i - p b i| ≤ |p a i - c (p a) j| + |c (p a) j - p b i| :=
        abs_sub_le (p a i) (c (p a) j) (p b i)
      have h2 : |c (p a) j - p b i| ≤ |c (p a) j - c (p b) j| + |c (p b) j - p b i| :=
        abs_sub_le (c (p a) j) (c (p b) j) (p b i)
      rw [abs_sub_comm (c (p b) j) (p b i)] at h2
      linarith
    have hlt_eps : ∑ i : Fin d, |p a i - p b i| < ε := by
      linarith [hsplit, hhead_dist, htri, htail_approx a, hmid_dist, htail_approx b]
    linarith [hsep a b hne]
  have hcard : N ≤ (M * r + 1) ^ r * 2 ^ (M * k + k) := by
    have h1 := Fintype.card_le_of_injective enc henc_inj
    simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_finset] using h1
  have hcard_real : (N : ℝ) ≤ (((M * r + 1 : ℕ) : ℝ) ^ r) * (2 : ℝ) ^ (M * k + k) := by
    exact_mod_cast hcard
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hNexp
  have hlog : t * (d : ℝ) ≤ (r : ℝ) * Real.log ((M * r + 1 : ℕ) : ℝ) +
      ((M * k + k : ℕ) : ℝ) * Real.log 2 := by
    have h1 : t * (d : ℝ) ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hNexp
      rwa [Real.log_exp] at this
    have h2 : Real.log (N : ℝ) ≤
        Real.log ((((M * r + 1 : ℕ) : ℝ) ^ r) * (2 : ℝ) ^ (M * k + k)) :=
      Real.log_le_log hN_pos hcard_real
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
    linarith
  have hk_le : (k : ℝ) ≤ (d : ℝ) / (B : ℝ) + 1 := by
    have hdiv : ((d - r) / B : ℕ) * B ≤ d := by
      have := Nat.div_mul_le_self (d - r) B
      omega
    have hdiv_r : (((d - r) / B : ℕ) : ℝ) * (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdiv
    have hBr : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
    have h3 : (((d - r) / B : ℕ) : ℝ) ≤ (d : ℝ) / (B : ℝ) := (le_div_iff₀ hBr).mpr hdiv_r
    have hk_eq : (k : ℝ) = (((d - r) / B : ℕ) : ℝ) + 1 := by simp [k]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : (r : ℝ) * Real.log ((M * r + 1 : ℕ) : ℝ) +
      ((M * k + k : ℕ) : ℝ) * Real.log 2 < t * (d : ℝ) := by
    have hmk : ((M * k + k : ℕ) : ℝ) = ((M : ℝ) + 1) * (k : ℝ) := by push_cast; ring
    rw [hmk]
    have h1 : ((M : ℝ) + 1) * (k : ℝ) * Real.log 2 ≤
        ((M : ℝ) + 1) * ((d : ℝ) / (B : ℝ) + 1) * Real.log 2 := by
      gcongr
    have h2 : ((M : ℝ) + 1) * ((d : ℝ) / (B : ℝ) + 1) * Real.log 2 =
        (((M : ℝ) + 1) * Real.log 2 / (B : ℝ)) * (d : ℝ) + ((M : ℝ) + 1) * Real.log 2 := by
      ring
    have h3 : (((M : ℝ) + 1) * Real.log 2 / (B : ℝ)) * (d : ℝ) < (t / 2) * (d : ℝ) := by
      have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      exact mul_lt_mul_of_pos_right hB_rate hdr
    dsimp [C0] at hd_big
    linarith
  linarith

end OMA.S_mo_285791

theorem OMA.solution : type_of% @OMA.S_mo_285791.main := OMA.S_mo_285791.w_main
